-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.PGap.t_trick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:15:54.144136+00:00
-- url     : https://prove2.me/submissions/0dc07557-dc57-4596-8e4b-61e8c18a7b25

import Definitions.hex_24.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGapAvg
import Definitions.hex_1f.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_MeasurableLift
import Definitions.hex_d7.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AeEqCosetAvgOfMemInvariantSubspace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.PGap
namespace PositivityTheory.KB.SpectralGap.PGap
theorem _root_.solution {I X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : ∀ t : ℝ, 0 < t → |I| ≤ (t * X + Y / t) / 10) :
    |I| ≤ 1 / 5 * (Real.sqrt X * Real.sqrt Y) := by
  set s := Real.sqrt X with hs_def
  set r := Real.sqrt Y with hr_def
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hXs : X = s ^ 2 := (Real.sq_sqrt hX).symm
  have hYr : Y = r ^ 2 := (Real.sq_sqrt hY).symm
  have key : ∀ δ : ℝ, 0 < δ → 10 * |I| ≤ 2 * (s * r) + δ * (r + s) := by
    intro δ hδ
    have ha : 0 < r + δ := by linarith
    have hb : 0 < s + δ := by linarith
    have ht : 0 < (r + δ) / (s + δ) := div_pos ha hb
    have h1 := h _ ht
    have e1 : (r + δ) / (s + δ) * X ≤ (r + δ) * s := by
      rw [hXs, div_mul_eq_mul_div, div_le_iff₀ hb]
      nlinarith [mul_nonneg ha.le hs, mul_nonneg (mul_nonneg ha.le hs) hδ.le]
    have e2 : Y / ((r + δ) / (s + δ)) ≤ r * (s + δ) := by
      rw [hYr, div_div_eq_mul_div, div_le_iff₀ ha]
      nlinarith [mul_nonneg hb.le hr, mul_nonneg (mul_nonneg hb.le hr) hδ.le]
    nlinarith
  by_contra hc
  push_neg at hc
  set δ := (|I| - 1 / 5 * (s * r)) * 10 / (r + s + 1) with hδ_def
  have hpos : 0 < r + s + 1 := by linarith
  have hδ : 0 < δ := by
    apply div_pos _ hpos
    linarith
  have hδ' : δ * (r + s + 1) = (|I| - 1 / 5 * (s * r)) * 10 := by
    rw [hδ_def]
    field_simp
  nlinarith [key δ hδ]
end PositivityTheory.KB.SpectralGap.PGap
