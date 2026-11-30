-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.lpNorm_adversarialPoint_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:00:11.202513+00:00
-- url     : https://prove2.me/submissions/1c69e8d4-4cae-48ab-ad34-3c030e1e9b11

import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Theorems.hex_55.hex_8b.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lpPower_adversarialPoint

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution (data : LowerCompletionData p d T)
    (hp : 0 < p) (hT : 1 ≤ T)
    (hDelta : data.Delta = (T : ℝ) ^ (-1 / p))
    (hsteps : ∀ t < T,
      (∀ s < t, data.sigma s ≠ data.sigma t) ∧
      (data.xi t = 1 ∨ data.xi t = -1)) :
    lpNorm p (adversarialPoint data) = 1 := by
  have hTreal : 0 < (T : ℝ) := by exact_mod_cast hT
  have hDeltaNonneg : 0 ≤ data.Delta := by rw [hDelta]; positivity
  have hpower := lpPower_adversarialPoint data hp hDeltaNonneg hsteps
  unfold lpNorm O3.lpNorm
  rw [hpower, hDelta, ← Real.rpow_mul hTreal.le]
  have hexp : (-1 / p) * p = -1 := by field_simp [hp.ne']
  rw [hexp, Real.rpow_neg_one]
  have hcancel : (T : ℝ) * (T : ℝ)⁻¹ = 1 := by field_simp [hTreal.ne']
  rw [hcancel, Real.one_rpow]
end V7.Stage5AboveTwoLowerS5A2Envelope
