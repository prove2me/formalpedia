-- Prove2me | solution 1 for ssc_d1_boolean_value
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:38.332658+00:00
-- url     : https://prove2.me/submissions/a4ae5565-005a-404c-b1e0-01961bbbe8b7

import Definitions.hex_2b.hex_2b.Def_SscBooleanLift
import Mathlib.Algebra.BigOperators.Ring.Finset
private theorem allProduct {R : Type} [CommSemiring R] {n : ℕ} (p : Fin n → Bool) :
    Finset.univ.prod (fun i => if p i then (1:R) else 0) =
      (if (List.finRange n).all p then 1 else 0) := by
  classical
  by_cases h : ∀ i, p i = true
  · have all : (List.finRange n).all p = true := List.all_eq_true.mpr (fun i _ => h i)
    simp [h, all]
  · obtain ⟨i,hi⟩ := Classical.not_forall.mp h
    have no : (List.finRange n).all p ≠ true := fun all =>
      hi (List.all_eq_true.mp all i (List.mem_finRange _))
    rw [if_neg no]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem solution {l r e : ℕ} (s prec : ℕ) (G : Ssc.Network l r e) :
    Ssc.D1.value (Ssc.D1.booleanLift s prec G) (Ssc.D1.booleanEntry s prec G) =
      Polynomial.C (Ssc.contraction G : ZMod (2^prec)) := by
  classical
  let R := Polynomial (ZMod (2^prec))
  have term (x : Fin e → Bool) :
      Finset.univ.prod (fun i => if (G.left i).eval ((Ssc.leftEdges G i).map x) then (1:R) else 0) *
      Finset.univ.prod (fun i => if (G.right i).eval ((Ssc.rightEdges G i).map x) then (1:R) else 0) =
      (if Ssc.entryOK G x then (1:R) else 0) := by
    rw [allProduct, allProduct]
    unfold Ssc.entryOK
    split <;> split <;> simp_all
  have total : Finset.univ.sum (fun x : Fin e → Bool => if Ssc.entryOK G x then (1:R) else 0) =
      (Ssc.contraction G : R) := by
    exact (Finset.natCast_card_filter _ _).symm
  unfold Ssc.D1.value
  change (Finset.univ.sum (fun x : Fin e → Bool =>
      Finset.univ.prod (fun i => if (G.left i).eval ((Ssc.leftEdges G i).map x) then (1:R) else 0) *
      Finset.univ.prod (fun i => if (G.right i).eval ((Ssc.rightEdges G i).map x) then (1:R) else 0))).modByMonic
      (Polynomial.X^1) = _
  simp_rw [term]
  rw [total]
  change (Ssc.contraction G : Polynomial (ZMod (2^prec))).modByMonic
      ((Polynomial.X : Polynomial (ZMod (2^prec))) ^ (1:ℕ)) = _
  simp [Polynomial.modByMonic_X]
