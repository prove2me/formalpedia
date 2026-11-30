-- Prove2me | solution 1 for Kyprianou.Ch06.geometricCountTailRectangleFactorisation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:02:29.864047+00:00
-- url     : https://prove2.me/submissions/d5e9285e-a289-439a-94b4-03521a96c03b

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
open MeasureTheory Set Function
open scoped ENNReal
set_option autoImplicit false

/-- Extend factorisation from geometric count atoms to the survival tail. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Omega → WithTop Nat) (hZ : Measurable Z)
    (A : Set Omega) (hA : MeasurableSet A) (c : ENNReal)
    (h : ∀ z : WithTop Nat, P (A ∩ Z ⁻¹' {z}) = c * P (Z ⁻¹' {z}))
    (n : Nat) :
    P (A ∩ {w | (n : WithTop Nat) ≤ Z w}) =
      c * P {w | (n : WithTop Nat) ≤ Z w} := by
  let T := {z : WithTop Nat // (n : WithTop Nat) ≤ z}
  let B : T → Set Omega := fun z => Z ⁻¹' {z.val}
  have hm (z : T) : MeasurableSet (B z) := hZ (measurableSet_singleton _)
  have hd : Pairwise (Disjoint on B) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro w hw hv
    exact hij (Subtype.ext ((show Z w = i.val from hw).symm.trans
      (show Z w = j.val from hv)))
  have hu : (⋃ z, B z) = {w | (n : WithTop Nat) ≤ Z w} := by
    ext w
    simp only [mem_iUnion, mem_ofPred_eq, B, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨z, hz⟩
      exact hz.symm ▸ z.property
    · intro hw
      exact ⟨⟨Z w, hw⟩, rfl⟩
  rw [← hu, inter_iUnion, measure_iUnion
    (fun i j hij => (hd hij).mono (inter_subset_right) (inter_subset_right))
    (fun i => hA.inter (hm i)), measure_iUnion hd hm]
  simp_rw [B, h]
  rw [ENNReal.tsum_mul_left]
