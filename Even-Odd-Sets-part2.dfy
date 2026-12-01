/* Parts 1 + 2 combined.
   Team members and student IDs: TODO - add before submission.
	Conor McCarthy 23372443
*/

/*** Even ***/

 ghost predicate isEven(n: int) {
  exists m: int :: n == 2 * m
}
function checkEven(n: int) : (b: bool) {
	n % 2 == 0
}
// The next three lemmas prove that modulo-based definition is equivalent to existential-based definition
lemma EvenModulo(n: int)
  ensures isEven(n) ==> n % 2 == 0
{}
lemma ModuloEven(n: int)
  ensures n % 2 == 0 ==> isEven(n)
{
	if n % 2 == 0 {
	  var m := n / 2;
	  assert n == 2 * m; // Hint for Dafny to choose n/2 as witness for the existential in the isEven predicate
	}
}
lemma checkEvenCorrect(n: int)
  ensures checkEven(n) <==> isEven(n)
{
	EvenModulo(n);
	ModuloEven(n);
}
// Useful lemma that may be used later
// It shows that the product of two integers is even if at least one of them is even
lemma EvenTimesAny(n1: int, n2: int)
  ensures isEven(n1) || isEven(n2) ==> isEven(n1 * n2)
{
  if isEven(n1) {
	  var m1 := n1 / 2;
	  assert n1 * n2 == 2 * (m1 * n2);
  } else if isEven(n2) {
	  var m2 := n2 / 2;
	  assert n1 * n2 == 2 * (n1 * m2);
  }
}

/*** Odd ***/

ghost predicate isOdd(n: int) {
  exists m: int :: n == 2 * m + 1
}
function checkOdd(n: int): (b: bool) {
	n % 2 != 0
}
lemma OddModulo(n: int)
  ensures isOdd(n) ==> n % 2 != 0
{}
lemma ModuloOdd(n: int)
  ensures n % 2 != 0 ==> isOdd(n)
{ // TODO: complete his proof
  if n % 2 != 0 {
	  var m := n / 2;
	  assert n == 2 * m + 1; 
	}
}
lemma checkOddCorrect(n: int)
  ensures checkOdd(n) <==> isOdd(n)
{ // TODO: complete his proof
  OddModulo(n);
	ModuloOdd(n);
}
lemma OddTimesOdd(n1: int, n2: int)
  ensures isOdd(n1) && isOdd(n2) ==> isOdd(n1 * n2)
{ // TODO
  if isOdd(n1) && isOdd(n2) {
    var m1: int :| n1 == 2 * m1 + 1;
    var m2: int :| n2 == 2 * m2 + 1;

    // n1*n2 = 4*m1*m2 + 2*m1 + 2*m2 + 1 = 2*(2 * m1 * m2 + m1 + m2) + 1
    var m := 2 * m1 * m2 + m1 + m2; 

    assert n1 * n2 == 2 * m + 1;
    assert isOdd(n1 * n2);
  }
}

/*** Even & Odd ***/

lemma NotEvenANDOdd(n: int)
  ensures !(isEven(n) && isOdd(n))
{ 
}

lemma EvenOrOdd(n: int)
  ensures isEven(n) || isOdd(n)
{ // TODO: complete this proof
  if n % 2 == 0 {
    var m := n / 2;
    assert n == 2 * m;
    assert isEven(n);
  } else {
    var m := n / 2;
    assert n == 2 * m + 1;
    assert isOdd(n);
  }
}

function invertParity(n: int): (m: int) {
	n + 1
}

lemma InvertParityCorrect(n: int)
  ensures isEven(n) ==> isOdd(invertParity(n))
  ensures isOdd(n) ==> isEven(invertParity(n))
{ // TODO: complete this proof
  if isEven(n) {
    var m: int :| n == 2 * m;
    assert invertParity(n) == 2 * m + 1;
    assert isOdd(invertParity(n));
  }

  if isOdd(n) {
    var m: int :| n == 2 * m + 1;
    assert invertParity(n) == 2 * (m + 1);
    assert isEven(invertParity(n));
  }
}


/*** Even and Odd Sets ***/

/* A set is represented as a sequence with no duplicates */
predicate isSet(s: seq<int>) {
 // TODO: complete this predicate
  forall i, j :: 0 <= i < j < |s| ==> s[i] != s[j]
}

// hint don't use return statements. Set b instead.
 method checkSet(s: seq<int>) returns (b: bool)
  ensures b <==> isSet(s) { // TODO: complete this method
   
  var d:= true;
  var i: int := 0;
  var ij: int := 0;
  while i < |s|
    invariant 0 <= i <= |s|
    //invariant d ==> forall q :: 0 <= q  < i < |s| ==> s[q] != s[i]
    //invariant d ==>forall p,q ::  (0 <= q  < p <= i < |s|) ==> s[q] != s[p]
    invariant !d ==> !isSet(s)
    invariant i == |s| ==> d
    invariant !d ==> i < |s|
    invariant d && ij == |s|*|s| ==>forall p,q ::  (0 <= q  < p <= i < |s|) ==> s[q] != s[p]
    decreases |s| -i
  {
    var j: int := 0;
    while j < |s|
      invariant 0<= j<=|s|
      invariant !d ==> !isSet(s)
      invariant j<=|s|
      invariant d && i == |s| ==>forall p, q :: 0 <= p < |s| && 0 <= q < |s| && s[p] == s[q] ==> p == q
      invariant d && i == |s| ==>isSet(s)
      
      //invariant exists p,q :: (0 <=p<|s| && 0<=q<|s| && p != q && s[p] == s[q]) ==> j<|s|
      decreases |s| -j
    {
      if(s[i] == s[j]){
        d:= (i==j);
        assert d ==> i==j;
        assert !d <==> s[i] == s[j] && i != j;
        assert !d ==> (exists p,q :: (0 <=p<|s| && 0<=q<|s| && p != q && s[p] == s[q]));   
      }
      if (!d){
        break;
      }
      j:= j + 1;
      ij:= i*j;
    } 
    if (!d){
      assert !isSet(s);
      break;
    }
    i:= i + 1;
    
    //assert d ==> forall q ::  (0 <= q < i < |s|) ==> s[q] != s[i];
    
    //if (innerCount == |s|){outerCount := outerCount +1;}
  }
  //assert i<|s| <==> !isSet(s);
  //assert i==|s| <==> isSet(s);
  

  assert d && i==|s| ==> forall p, q :: 0 <= p < |s| && 0 <= q < |s| && s[p] == s[q] ==> p == q;
  assert i!=|s| <==> !d;
  assert !d ==> (exists p,q :: (0 <=p<|s| && 0<=q<|s| && p != q && s[p] == s[q]));

  
  assert (forall p, q :: 0 <= p < |s| && 0 <= q < |s| && s[p] == s[q] ==> p == q) <==> isSet(s);
  assert (exists p,q :: (0 <=p<|s| && 0<=q<|s| && p != q && s[p] == s[q])) <==> !isSet(s);

  assert ((d==> isSet(s)) && (!d==> !isSet(s))) <==> (d <==> isSet(s));


  b := d;
  //assert b ==> isSet(s);
  //assert !isSet(s) ==> !b;
  assert !b ==> !isSet(s);
  //assert b <==> isSet(s);
 }

/* An even set is a set where all elements are even */
ghost predicate isEvenSet(s: seq<int>) {
 // TODO: complete this predicate
  forall i :: 0 <= i < |s| ==> isEven(s[i])
} 


 method checkEvenSet(s: seq<int>) returns (b: bool)
   ensures b <==> isEvenSet(s)
 { // TODO: complete this method
  var d: bool := true;
  var i: int := 0;
  
  while i < |s|
    invariant 0 <= i <= |s|
    invariant d ==> forall j :: 0 <= j < i ==> isEven(s[j])
    invariant !d ==> exists r :: (r in s && !isEven(r))
    decreases |s| -i
  {
    if ((s[i])%2 == 1){
      d:=false;
      assert !isEven(s[i]);
      assert exists r :: (r in s && !isEven(r));
      assert !d ==> exists r :: (r in s && !isEven(r));
    }
    else if (d){
      ModuloEven(s[i]);
      assert isEven(s[i]);
      assert d;
    }
    i:= i + 1;
  }
  b := d;
 }

/* An odd set is a set where all elements are odd */
ghost predicate isOddSet(s: seq<int>) {
  // TODO: complete this predicate
  forall i :: 0 <= i < |s| ==> isOdd(s[i])
}

 method checkOddSet(s: seq<int>) returns (b: bool)
   ensures b <==> isOddSet(s)
 { // TODO: complete this method
  var d: bool := true;
  var i: int := 0;
  
  while i < |s|
    invariant 0 <= i <= |s|
    invariant d ==> forall j :: 0 <= j < i ==> isOdd(s[j])
    invariant !d ==> exists r :: (r in s && !isOdd(r))
    decreases |s| -i
  {
    if ((s[i])%2 == 0){
      d:=false;
      assert !isOdd(s[i]);
      assert exists r :: (r in s && !isOdd(r));
      assert !d ==> exists r :: (r in s && !isOdd(r));
    }
    else if (d){
      ModuloOdd(s[i]);
      assert isOdd(s[i]);
      assert d;
    }
    i:= i + 1;
  }
  b := d;
}

/*** Set Operations ***/

// For the following methods specify their behaviour so that your specification characterizes the allowed outputs,
// and as many relevant properties of the result as you can.
// Marks will be awarded for specifying as much as possible all relevant properties of the output.

/* Adds n to a set s, making sure it remains a set */
method addToSet(s: seq<int>, n: int) returns (b: seq<int>)
// TODO: Specify the behavior of this method so that your specification characterizes the allowed outputs,
  // Marks will be awarded for specifying as much as possible all relevant properties of the output.
  // Hint: You don't need to reimplement addToSet as a function to use in your specification.
  requires isSet(s)
  ensures isSet(b)
  ensures n in b
  ensures forall x :: x in b <==> (x in s || x == n)
{ // TODO: Implement the method
  if n in s {
    b := s;
  } else {
    b := s + [n];
  }
}

/* Unions two sets s1 and s2, returning a new set t */
method union(s1: seq<int>, s2: seq<int>) returns (t: seq<int>)
// TODO: Specify the behavior of this method so that your specification characterizes the allowed outputs,
// and as many relevant properties of the result as you can.
  requires isSet(s1)
  requires isSet(s2)
  ensures isSet(t)
  ensures forall x: int :: x in t <==> (x in s1 || x in s2)
{ // TODO: Implement the method
  t := s1;
  assert forall p: int :: (p in s1)==> p in t;
  for i := 0 to |s2|
  invariant isSet(t)
  invariant forall p: int :: p in t ==> (p in s1 || p in s2)
  invariant forall p: int :: (p in s1) ==> p in t
  invariant forall p: int :: 0<=p<i ==> s2[p] in t
  invariant 0 <= i <= |s2|
  {
    t := addToSet(t, s2[i]);
  }
  
}

/* Intersects two sets s1 and s2, returning a new set t */
method intersection(s1: seq<int>, s2: seq<int>) returns (t: seq<int>)
// TODO: Specify the behavior of this method so that your specification characterizes the allowed outputs,
// and as many relevant properties of the result as you can.
  requires isSet(s1)
  requires isSet(s2)
  ensures isSet(t)
  ensures forall x: int :: x in t <==> (x in s1 && x in s2)
  ensures |t| <= |s1|
{ // TODO: Implement the method
  t := [];
  var tSize := 0;
  assert isSet(t);
  assert (tSize == |t|);

  for i := 0 to |s1|
  invariant isSet(t)
  invariant forall x: int :: x in t ==> (x in s1 && x in s2)
  //invariant |t| <= |s1|
  invariant forall p: int :: 0 <= p <i && s1[p] in s2 ==> s1[p] in t
  invariant 0 <= i <= |s1|
  {
    if s1[i] in s2 {
      tSize := tSize + 1;
      t := addToSet(t,s1[i]);
      assert (s1[i] in s1);
      assert (s1[i] in s2);
      assert (s1[i] in t);
    }
  }
}

/* Difference of two sets s1 and s2, returning a new set t = s1 - s2 */
method difference(s1: seq<int>, s2: seq<int>) returns (t: seq<int>)
// TODO: Specify the behavior of this method so that your specification characterizes the allowed outputs,
// and as many relevant properties of the result as you can.
  requires isSet(s1)
  requires isSet(s2)
  ensures isSet(t)
  ensures forall x: int :: x in t <==> (x in s1 && x !in s2)
  ensures |t| <= |s1|
{ // TODO: Implement the method
   t := [];

  for i := 0 to |s1|
  invariant isSet(t)
  invariant forall x: int :: x in t ==> (x in s1 && !(x in s2))
  invariant forall p: int :: 0 <= p <i && !(s1[p] in s2) ==> s1[p] in t
  invariant 0 <= i <= |s1|
  {
    if s1[i] !in s2 {
      t := addToSet(t,s1[i]);
    }
  }
}

/* Multiplies each element of a set s by n, returning a new set t */
method setScale(s: seq<int>, n: int) returns (t: seq<int>)
// TODO: Specify the behavior of this method so that your specification characterizes the allowed outputs,
// and as many relevant properties of the result as you can.
  requires isSet(s)
  ensures isSet(t)
  ensures forall x :: x in t ==>
    exists y :: y in s && x == y * n
  ensures forall x :: x in s ==> x * n in t
{ // TODO: Implement the method
  t := [];

  for i := 0 to |s|
  invariant isSet(t)
  //invariant forall x: int :: x in t ==> (exists y :: y in s && x == y * n)
  //invariant |t| <= |s1|
  invariant forall x: int :: 0 <= x <i ==> s[x] * n in t
  invariant 0 <= i <= |s|
  {
  t := addToSet(t, s[i] * n);
  }
}

/* Computes the product set of two sets s1 and s2, returning a new set t = { n * m | n in s1, m in s2 }  */
method setProduct(s1: seq<int>, s2: seq<int>) returns (t: seq<int>)
// TODO: Specify the behavior of this method so that your specification characterizes the allowed outputs,
// and as many relevant properties of the result as you can.
  requires isSet(s1)
  requires isSet(s2)
  ensures isSet(t)
  ensures forall x :: x in t ==>
    exists n, m :: n in s1 && m in s2 && x == n * m
  ensures forall n, m :: n in s1 && m in s2 ==> n * m in t
{ // TODO: Implement the method
  t := [];
  assert isSet(t);
  for i := 0 to |s1|
  invariant isSet(t)
  //invariant forall x: int :: x in t ==> (exists y :: y in s && x == y * n)
  //invariant |t| <= |s1|
  //invariant forall x: int :: 0 <= x <i ==> 
  invariant 0 <= i <= |s1|
  {
    for j := 0 to |s2|
    invariant isSet(t);
    invariant 0 <= j <= |s2|
    {
      t := addToSet(t, s1[i] * s2[j]);
    }
  }
}

/* Converts an even set to an odd set by inverting the parity of each element  
   Hint: Use the invertParity function */
method invertParitySet(s: seq<int>) returns (t:seq<int>)
// TODO: Specify the behavior of this method so that your specification characterizes the allowed outputs,
// and as many relevant properties of the result as you can.
  requires isSet(s)
  ensures isSet(t)
  ensures forall x :: x in t ==>
    exists y :: y in s && x == y + 1
  ensures forall x :: x in s ==> x + 1 in t
{ // TODO: Implement the method
  t := [];

  for i := 0 to |s|
  {
    t := addToSet(t, invertParity(s[i]));

  }
}

