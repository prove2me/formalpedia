-- Prove2me | solution 1 for dyadicScale_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:09:15.677698+00:00
-- url     : https://prove2.me/submissions/c585cd66-5036-4abd-87ca-6bf4abe67e23

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining

set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {D : ℝ} (hD : 0 < D) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    dyadicScale D k₂ ≤ dyadicScale D k₁ := by
  unfold dyadicScale
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hD)
  apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
  simp only [neg_le_neg_iff, Int.ofNat_le]
  exact h
