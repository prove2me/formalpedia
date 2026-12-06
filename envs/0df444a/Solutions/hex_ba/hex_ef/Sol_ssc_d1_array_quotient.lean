-- Prove2me | solution 1 for ssc_d1_array_quotient
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:01.595529+00:00
-- url     : https://prove2.me/submissions/ccd0dfef-552e-4b8d-be17-c7e11a44e4db

import Definitions.hex_7c.hex_21.Def_SscRingCode
namespace ArrayProof
open Ssc.D1
open RingCode

@[simp] private theorem ofFn_get {X : Type} {n : ℕ} (f : Fin n → X) (i : Fin n) :
    (Vector.ofFn f).get i=f i := by change (Vector.ofFn f)[i.val]=_; simp
@[simp] private theorem constant_get {X : Type} {n : ℕ} (x : X) (i : Fin n) :
    (Vector.replicate n x).get i=x := by change (Vector.replicate n x)[i.val]=_; simp

private theorem foldPowers {X R : Type} [CommRing R] (read : X → R) (u : R)
    (n : ℕ) (f : Fin n → X) :
    (List.ofFn f).foldr (fun a t => read a+u*t) 0=∑ i : Fin n, read (f i)*u^i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.foldr_cons,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem shiftValue {X R : Type} [CommRing R] {d : ℕ} (ops : RingCode X) (read : X → R)
    (h : ops.Correct read) (low x : Vector X (d+1)) (u : R) (relation : u^(d+1) = -evaluate read u low) :
    evaluate read u (ops.shift low x)=u*evaluate read u x := by
  obtain ⟨z,_,sub,mul⟩ := h
  let prev : Fin (d+1) → X := Fin.cases ops.zero (fun j => x.get j.castSucc)
  let c := read (x.get (Fin.last d))
  let tail := ∑ j : Fin d, read (x.get j.castSucc)*u^j.val
  have withoutLast : (∑ i : Fin (d+1), read (prev i)*u^i.val)=u*tail := by
    rw [Fin.sum_univ_succ]
    simp only [prev,Fin.cases_zero,Fin.cases_succ,z,zero_mul,zero_add,Fin.val_succ,pow_succ]
    dsimp [tail]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have split : evaluate read u x=tail+c*u^d := by
    unfold evaluate
    rw [Fin.sum_univ_castSucc]
    rfl
  have coefficients : ∑ i : Fin (d+1), (c*read (low.get i))*u^i.val=c*evaluate read u low := by
    simp [evaluate,Finset.mul_sum,mul_assoc]
  unfold evaluate
  change (∑ i : Fin (d+1), read ((ops.shift low x).get i)*u^i.val)=u*evaluate read u x
  simp only [RingCode.shift,ofFn_get,sub,mul,sub_mul,Finset.sum_sub_distrib]
  change (∑ i : Fin (d+1), read (prev i)*u^i.val)-(∑ i : Fin (d+1), (c*read (low.get i))*u^i.val) = _
  rw [withoutLast,coefficients,split,show u*(tail+c*u^d)=u*tail+c*u^(d+1) by rw [pow_succ]; ring,relation]
  ring

private theorem quotientCorrect {X R : Type} [CommRing R] {d : ℕ} (ops : RingCode X) (read : X → R)
    (h : ops.Correct read) (low : Vector X (d+1)) (u : R) (root : u^(d+1) = -evaluate read u low) :
    (ops.quotient low).Correct (evaluate read u) := by
  obtain ⟨zero,add,sub,mul⟩ := h
  have empty : evaluate read u (Vector.replicate (d+1) ops.zero)=0 := by simp [evaluate,zero]
  have fstep (x buf : Vector X (d+1)) (b : X) :
      evaluate read u (Vector.ofFn (fun i => ops.add (ops.mul b (x.get i)) ((ops.shift low buf).get i))) =
        read b*evaluate read u x+u*evaluate read u buf := by
    rw [←shiftValue ops read ⟨zero,add,sub,mul⟩ low buf u root]
    simp [evaluate,add,mul,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  refine ⟨empty,?_,?_,?_⟩
  · intro x y
    simp [quotient,evaluate,add,add_mul,Finset.sum_add_distrib]
  · intro x y
    simp [quotient,evaluate,sub,sub_mul,Finset.sum_sub_distrib]
  · intro x y
    let step := fun b (buf : Vector X (d+1)) => let shifted := ops.shift low buf
      Vector.ofFn (fun i => ops.add (ops.mul b (x.get i)) (shifted.get i))
    have loop (cs : List X) :
        evaluate read u (cs.foldr step (Vector.replicate (d+1) ops.zero)) =
          evaluate read u x * cs.foldr (fun b v => read b+u*v) 0 := by
      induction cs with
      | nil => simpa only [List.foldr_nil,mul_zero] using empty
      | cons b cs ih =>
        simp only [List.foldr_cons,step]
        rw [fstep,ih]
        ring
    have list : y.toList=List.ofFn y.get := by
      calc
        y.toList = (Vector.ofFn (fun i : Fin (d+1) => y[i.val])).toList := by rw [Vector.ofFn_getElem]
        _ = _ := Vector.toList_ofFn
    change evaluate read u (y.toList.foldr step (Vector.replicate (d+1) ops.zero))=_
    rw [loop,list,foldPowers]
    rfl

end ArrayProof

theorem solution {X R : Type} [CommRing R] {d : ℕ} (ops : Ssc.D1.RingCode X) (read : X → R) (correct : ops.Correct read)
    (low : Vector X (d+1)) (u : R) (root : u^(d+1) = -Ssc.D1.RingCode.evaluate read u low) :
    (ops.quotient low).Correct (Ssc.D1.RingCode.evaluate read u) := by
  exact ArrayProof.quotientCorrect ops read correct low u root
