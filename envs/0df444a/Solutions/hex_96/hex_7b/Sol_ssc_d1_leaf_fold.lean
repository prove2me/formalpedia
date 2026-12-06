-- Prove2me | solution 1 for ssc_d1_leaf_fold
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:45.46791+00:00
-- url     : https://prove2.me/submissions/e4d3f169-27ae-45d4-86a3-679369af4bd4

import Definitions.hex_5c.hex_34.Def_SscFiniteTree
import Mathlib.Algebra.BigOperators.Fin
namespace FiniteLeafProof
open Ssc.D1

private theorem sum {X R : Type} [CommRing R] (ops : RingCode X) (read : X → R) (ok : ops.Correct read)
    (n : ℕ) (term : (Fin n → Bool) → X) (acc : X) :
    read (ops.foldBits n term acc)=read acc+∑ bits, read (term bits) := by
  induction n generalizing acc with
  | zero =>
    change read (ops.add acc (term Fin.elim0))=_
    rw [ok.2.1,Fintype.sum_unique]
    rfl
  | succ n ih =>
    let concat := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    have split := concat.sum_comp (fun bits => read (term bits))
    rw [Fintype.sum_prod_type,Fintype.sum_bool] at split
    simp only [RingCode.foldBits,ih,←split]
    change (read acc+(∑ bits, read (term (Fin.cons false bits))))+
        (∑ bits, read (term (Fin.cons true bits)))=
      read acc+((∑ bits, read (term (Fin.cons true bits)))+
        (∑ bits, read (term (Fin.cons false bits))))
    ac_rfl

private theorem product {X R V : Type} [CommRing R] (ops : RingCode X) (read : X → R) (ok : ops.Correct read)
    (one : X) (unit : read one=1) (val : V → X) (xs : List V) :
    read (xs.foldr (fun g y => ops.mul (val g) y) one)=(xs.map (fun g => read (val g))).prod := by
  induction xs with
  | nil => simpa using unit
  | cons g gs ih => simp only [List.foldr_cons,List.map_cons,List.prod_cons,ok.2.2.2,ih]

end FiniteLeafProof

theorem solution {X R : Type} [CommRing R] (ops : Ssc.D1.RingCode X) (read : X → R) (ok : ops.Correct read)
    (one : X) (unit : read one=1) {l r e : ℕ} (lp : Fin l → List (Fin e)) (rp : Fin r → List (Fin e))
    (left : Fin l → List Bool → X) (right : Fin r → List Bool → X) :
    read (ops.leafSum one lp rp left right)=
      ∑ x : Fin e → Bool, Ssc.D1.vertexProduct lp (fun v args => read (left v args)) x *
        Ssc.D1.vertexProduct rp (fun v args => read (right v args)) x := by
  unfold Ssc.D1.RingCode.leafSum
  rw [FiniteLeafProof.sum ops read ok,ok.1,zero_add]
  apply Finset.sum_congr rfl
  intro x _
  simp only [ok.2.2.2,Ssc.D1.RingCode.leafProduct,FiniteLeafProof.product ops read ok one unit,
    Ssc.D1.vertexProduct,Fin.prod_univ_def]
