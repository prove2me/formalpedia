-- Prove2me | solution 1 for O3.euclideanEstimate_oneStep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:44:06.862039+00:00
-- url     : https://prove2.me/submissions/96b414d9-d9ae-4b20-a552-411eb1e56d76

import Definitions.hex_99.hex_80.Def_O3_Stage8EuclideanPhase
import Definitions.hex_e2.hex_0a.Def_O3_Stage8EuclideanRadius
import Definitions.hex_eb.hex_e9.Def_O3_Stage8EuclideanGap
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_36.hex_3a.Thm_O3_Stage2RouteD_pairing_smul_right
import Theorems.hex_80.hex_0f.Thm_O3_Stage3Anchor_firstOrderConvex_of_coordinateGradient
import Theorems.hex_34.hex_db.Thm_O3_euclideanA_increment_pos
import Theorems.hex_1f.hex_70.Thm_O3_euclideanA_nonneg
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_43.hex_0f.Thm_O3_euclideanBarycenter_balance
import Theorems.hex_e7.hex_ab.Thm_O3_euclideanBarycenter_sub
import Theorems.hex_3c.hex_1a.Thm_O3_euclideanEstimateFunction_strongLower
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_9d.hex_56.Thm_O3_euclideanWeight_sq_eq_next
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.euclideanA_succ
attribute [local simp] O3.euclideanA_zero
attribute [local simp] O3.euclideanEstimateState_zero
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d : ℕ}
    (P : AdmissibleInstance d 2) {M : ℝ} (hM : 0 < M) (k : ℕ)
    (hprev : euclideanA k *
        P.f (euclideanEstimateState P M k).accelerated ≤
      euclideanEstimateMinimum P M k)
    (hguard : (euclideanEstimateGuard P M k).Holds) :
    euclideanA (k + 1) *
        P.f (euclideanEstimateState P M (k + 1)).accelerated ≤
      euclideanEstimateMinimum P M (k + 1) := by
  let A := euclideanA k
  let a := euclideanWeight A
  let Aplus := euclideanA (k + 1)
  let xA := (euclideanEstimateState P M k).accelerated
  let z := euclideanEstimateMinimizer P M k
  let y := euclideanEstimateQuery P M k
  let observation := euclideanEstimateObservation P M k
  let g := observation.gradient
  let zNext := euclideanEstimateMinimizer P M (k + 1)
  let xNext := (euclideanEstimateState P M (k + 1)).accelerated
  have hA : 0 ≤ A := euclideanA_nonneg k
  have ha : 0 < a := euclideanA_increment_pos k
  have hAplus : Aplus = A + a := by rfl
  have hAplusPos : 0 < Aplus := by rw [hAplus]; positivity
  have haSq : a ^ 2 = Aplus := by
    exact euclideanWeight_sq_eq_next k
  have hy : y = euclideanBarycenter A a xA z := rfl
  have hxNext : xNext = euclideanBarycenter A a xA zNext := rfl
  have hdisp : xNext - y = (a / Aplus) • (zNext - z) := by
    rw [hy, hxNext, hAplus]
    exact euclideanBarycenter_sub (ne_of_gt hAplusPos) xA z zNext
  have hratio : 0 ≤ a / Aplus := div_nonneg ha.le hAplusPos.le
  have hnorm : lpNorm 2 (xNext - y) =
      (a / Aplus) * lpNorm 2 (zNext - z) := by
    rw [hdisp, Stage2RouteC.lpNorm_smul (by norm_num)]
    rw [abs_of_nonneg hratio]
  have hquad : Aplus * (M / 2 * (lpNorm 2 (xNext - y)) ^ (2 : ℕ)) =
      M / 2 * (lpNorm 2 (zNext - z)) ^ (2 : ℕ) := by
    rw [hnorm]
    field_simp [ne_of_gt hAplusPos]
    nlinarith
  have hlinstep : Aplus * pairing g (xNext - y) =
      a * pairing g (zNext - z) := by
    rw [hdisp, Stage2RouteD.pairing_smul_right]
    field_simp [ne_of_gt hAplusPos]
  have hfirst : P.f y + pairing g (xA - y) ≤ P.f xA := by
    have hf := Stage3Anchor.firstOrderConvex_of_coordinateGradient
      P.convex P.gradient_spec y xA
    simpa only [g, observation, euclideanEstimateObservation,
      PairOracle.observe, AdmissibleInstance.oracle] using hf
  have hbalanceVec : A • (xA - y) + a • (z - y) = 0 := by
    rw [hy]
    apply euclideanBarycenter_balance
    rw [← hAplus]
    exact ne_of_gt hAplusPos
  have hbalance : A * pairing g (xA - y) +
      a * pairing g (z - y) = 0 := by
    have hp := congrArg (fun v : Vec d => pairing g v) hbalanceVec
    simp only [pairing, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hp ⊢
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    convert hp using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsplit : pairing g (zNext - z) =
      pairing g (zNext - y) + pairing g (y - z) := by
    unfold pairing
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring
  have hantisym : pairing g (y - z) = -pairing g (z - y) := by
    unfold pairing
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring
  have hmodel : Aplus * P.f y + a * pairing g (zNext - z) ≤
      A * P.f xA + a * (P.f y + pairing g (zNext - y)) := by
    rw [hAplus]
    rw [hsplit, hantisym]
    nlinarith
  have hguardRaw : P.f xNext ≤ P.f y + pairing g (xNext - y) +
      M / 2 * (lpNorm 2 (xNext - y)) ^ (2 : ℕ) := by
    simpa [euclideanEstimateGuard, GuardCheck.Holds, upperModelGuard,
      xNext, y, observation, g, euclideanEstimateObservation,
      PairOracle.observe, AdmissibleInstance.oracle] using hguard
  have hguardScaled := mul_le_mul_of_nonneg_left hguardRaw hAplusPos.le
  have hupper : Aplus * P.f xNext ≤
      A * P.f xA + a * (P.f y + pairing g (zNext - y)) +
        M / 2 * (lpNorm 2 (zNext - z)) ^ (2 : ℕ) := by
    nlinarith [hmodel, hlinstep, hquad]
  have hstrong : euclideanEstimateFunction P M k z +
      M / 2 * (lpNorm 2 (zNext - z)) ^ (2 : ℕ) ≤
      euclideanEstimateFunction P M k zNext := by
    have hs := euclideanEstimateFunction_strongLower P hM k zNext
    simpa only [z, zNext, euclideanEstimateMinimum] using hs
  have hupdate : euclideanEstimateFunction P M (k + 1) zNext =
      euclideanEstimateFunction P M k zNext +
        a * (P.f y + pairing g (zNext - y)) := by
    rfl
  have hprev' : A * P.f xA ≤ euclideanEstimateFunction P M k z := by
    simpa only [A, xA, z, euclideanEstimateMinimum] using hprev
  change Aplus * P.f xNext ≤ euclideanEstimateFunction P M (k + 1) zNext
  rw [hupdate]
  nlinarith [hprev']
end O3
