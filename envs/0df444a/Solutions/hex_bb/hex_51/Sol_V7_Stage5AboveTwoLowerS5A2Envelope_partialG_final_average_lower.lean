-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.partialG_final_average_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:03:28.048603+00:00
-- url     : https://prove2.me/submissions/e28a9b8b-0070-4e91-a646-3f31ea55e586

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Theorems.hex_a5.hex_10.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lpNorm_averageDirection
import Theorems.hex_69.hex_f8.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_real_sum_range_id
import Theorems.hex_58.hex_5a.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_pairing_averageDirection
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_35.hex_57.Thm_O3_abs_pairing_le_lpNorm_mul
import Theorems.hex_f8.hex_95.Thm_O3_holderConjugate_conjugateExponent
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution (data : LowerCompletionData p d T)
    (hp : 1 < p) (hT : 1 ≤ T)
    (hDelta : data.Delta = (T : ℝ) ^ (-1 / p))
    (hsteps : ∀ t < T,
      (∀ s < t, data.sigma s ≠ data.sigma t) ∧
      (data.xi t = 1 ∨ data.xi t = -1) ∧
      ResistingMaximumAt data t) (x : Point d) :
    -data.Delta * lpNorm p x - (T - 1 : ℕ) * data.delta / 2 ≤
      data.partialG (T - 1) x := by
  have hlast : T - 1 < T := by omega
  have hTreal : 0 < (T : ℝ) := by exact_mod_cast hT
  have hsumPieces : (Finset.range T).sum (fun i =>
      data.xi i * x (data.sigma i) - (i : ℝ) * data.delta) ≤
      (T : ℝ) * data.partialG (T - 1) x := by
    calc
      _ ≤ (Finset.range T).sum (fun _i => data.partialG (T - 1) x) := by
        apply Finset.sum_le_sum
        intro i hi
        have hiT := Finset.mem_range.mp hi
        exact ((hsteps (T - 1) hlast).2.2 x).1 i
          (by omega : i ≤ T - 1)
      _ = (T : ℝ) * data.partialG (T - 1) x := by simp
  have hpair := pairing_averageDirection data
    (fun t ht => (hsteps t ht).1) hT x
  have hsumId := real_sum_range_id T
  have hsumExpand : (Finset.range T).sum (fun i =>
      data.xi i * x (data.sigma i) - (i : ℝ) * data.delta) =
      (Finset.range T).sum (fun i => data.xi i * x (data.sigma i)) -
        ((T : ℝ) * (T - 1 : ℕ) / 2) * data.delta := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsumId]
  rw [hsumExpand] at hsumPieces
  have hpairLower : -data.Delta * lpNorm p x ≤
      O3.pairing (averageDirection data) x := by
    have hholder := O3.abs_pairing_le_lpNorm_mul
      (O3.holderConjugate_conjugateExponent hp).symm
      (averageDirection data) x
    have hnorm := lpNorm_averageDirection data hp hT hDelta
      (fun t ht => ⟨(hsteps t ht).1, (hsteps t ht).2.1⟩)
    change O3.lpNorm (O3.conjugateExponent p) (averageDirection data) =
      data.Delta at hnorm
    rw [hnorm] at hholder
    linarith [neg_le_abs (O3.pairing (averageDirection data) x)]
  rw [hpair] at hpairLower
  have hTone : (0 : ℝ) < T := hTreal
  have hscaled : -(T : ℝ) * data.Delta * lpNorm p x ≤
      (Finset.range T).sum (fun i => data.xi i * x (data.sigma i)) := by
    have := mul_le_mul_of_nonneg_left hpairLower hTreal.le
    field_simp [hTreal.ne'] at this
    nlinarith
  nlinarith
end V7.Stage5AboveTwoLowerS5A2Envelope
