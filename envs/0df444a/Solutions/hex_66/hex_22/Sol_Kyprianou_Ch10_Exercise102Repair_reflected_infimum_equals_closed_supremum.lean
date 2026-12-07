-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.reflected_infimum_equals_closed_supremum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T04:49:27.301278+00:00
-- url     : https://prove2.me/submissions/7a9be3fc-018c-4c3f-b04b-b8ba5bcb6038

import Theorems.hex_a5.hex_c3.Thm_Kyprianou_Ch10_Exercise102Repair_of_real_sup_eq_sup_image
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Definitions.hex_25.hex_03.Def_AvramDividend_Classical_Reflection
import Theorems.hex_3b.hex_ff.Thm_AvramDividend_Classical_levy_path_bddBelow_finite_horizon

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 m}
    (R : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (X : ℝ≥0 → Ω → ℝ) (hR : ∀ t w, R.X t w = X 0 w-X t w)
    (x : ℝ) (t : ℝ≥0) (w : Ω) (h0 : X 0 w = x) :
    ENNReal.ofReal (R.X 0 w + -sInf {y : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ y = R.X s w}) =
      sSup ((fun s : ℝ≥0 => (Real.toNNReal (X s w-x) : ℝ≥0∞)) '' Iic t) := by
  let B := {y : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ y = R.X s w}
  have hB : BddBelow B := AvramDividend.Classical.levy_path_bddBelow_finite_horizon R t w
  have hB0 : B.Nonempty := ⟨_,0,zero_le,rfl⟩
  let S := (fun s : ℝ≥0 => X s w-x) '' Iic t
  have hS : S = -B := by
    ext y
    change (∃ s : ℝ≥0, s ≤ t ∧ X s w-x = y) ↔ -y ∈ B
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨s,hs,by rw [hR,h0]; ring⟩
    · rintro ⟨s,hs,he⟩
      rw [hR,h0] at he
      exact ⟨s,hs,by linarith⟩
  have hSb : BddAbove S := hS ▸ hB.neg
  have hSn : S.Nonempty := ⟨_,0,mem_Iic.mpr zero_le,rfl⟩
  have hImage : ENNReal.ofReal '' S =
      (fun s : ℝ≥0 => (Real.toNNReal (X s w-x) : ℝ≥0∞)) '' Iic t := by
    rw [Set.image_image]
    rfl
  change ENNReal.ofReal (R.X 0 w + -sInf B) = _
  rw [R.X_zero,zero_add,← Real.sSup_neg,← hS,Kyprianou.Ch10.Exercise102Repair.of_real_sup_eq_sup_image S hSn hSb,hImage]
