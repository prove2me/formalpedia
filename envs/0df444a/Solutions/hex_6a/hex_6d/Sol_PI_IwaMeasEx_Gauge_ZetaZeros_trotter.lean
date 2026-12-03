-- Prove2me | solution 1 for PI.IwaMeasEx.Gauge.ZetaZeros.trotter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:32:33.274148+00:00
-- url     : https://prove2.me/submissions/1637dd9a-824d-4b19-8a48-b6e961470c52

import Definitions.hex_7e.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RiemHaarOfSteps
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
import Theorems.hex_58.hex_83.Thm_PI_IwaMeasEx_Gauge_ZetaZeros_exp_pow_eqA
import Theorems.hex_f8.hex_29.Thm_P2M_PI_IwaMeasEx_Gauge_ZetaZeros_norm_exp_le__aa1051244721
import Theorems.hex_5d.hex_74.Thm_P2M_PI_IwaMeasEx_Gauge_ZetaZeros_norm_exp_sub_one_le__93399bed8e89
import Theorems.hex_34.hex_4d.Thm_P2M_PI_IwaMeasEx_Gauge_ZetaZeros_norm_exp_sub_one_sub_le__4525134a16a2
import Theorems.hex_73.hex_2e.Thm_P2M_PI_IwaMeasEx_Gauge_ZetaZeros_norm_pow_sub_pow_le__c36e19503d4e
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Gauge PI.IwaMeasEx.Gauge.ZetaZeros
open Filter Topology Formalism.MainNotions.S
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]
namespace PI.IwaMeasEx.Gauge.ZetaZeros
theorem _root_.solution (A B : 𝔸) :
    Tendsto (fun k : ℕ => (NormedSpace.exp ((k : ℝ)⁻¹ • A) * NormedSpace.exp ((k : ℝ)⁻¹ • B)) ^ k) atTop
      (𝓝 (NormedSpace.exp (A + B))) := by
  set r := ‖A‖ + ‖B‖ with hr
  have hr0 : 0 ≤ r := by positivity
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hC : Tendsto (fun k : ℕ => 7 * r ^ 2 * Real.exp r / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hC
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * r)
  filter_upwards [eventually_ge_atTop (N + 1)] with k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hkc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hkpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hN' : ((N : ℝ) + 1) ≤ (m : ℝ) + 1 := by exact_mod_cast hk
  have hk2 : 2 * r < (m : ℝ) + 1 := by linarith
  rw [hkc]
  set κ : ℝ := (m : ℝ) + 1 with hκ
  set a := κ⁻¹ • A with ha_def
  set b := κ⁻¹ • B with hb_def
  set ρ := κ⁻¹ * r with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, inv_mul_le_iff₀ hkpos]
    linarith
  have hna : ‖a‖ = κ⁻¹ * ‖A‖ := by
    rw [ha_def, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hkpos]
  have hnb : ‖b‖ = κ⁻¹ * ‖B‖ := by
    rw [hb_def, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hkpos]
  have hsum : ‖a‖ + ‖b‖ = ρ := by rw [hna, hnb, hρ, hr]; ring
  have haρ : ‖a‖ ≤ ρ := by linarith [norm_nonneg b]
  have hbρ : ‖b‖ ≤ ρ := by linarith [norm_nonneg a]
  have habρ : ‖a + b‖ ≤ ρ := (norm_add_le a b).trans hsum.le
  have ha1 : ‖a‖ ≤ 1 := haρ.trans hρ1
  have hb1 : ‖b‖ ≤ 1 := hbρ.trans hρ1
  have hab1 : ‖a + b‖ ≤ 1 := habρ.trans hρ1

  have hid : NormedSpace.exp a * NormedSpace.exp b - NormedSpace.exp (a + b) =
      (NormedSpace.exp b - 1 - b) + a * (NormedSpace.exp b - 1) + (NormedSpace.exp a - 1 - a) * NormedSpace.exp b -
        (NormedSpace.exp (a + b) - 1 - (a + b)) := by
    noncomm_ring
  have q1 : ‖NormedSpace.exp b - 1 - b‖ ≤ ρ ^ 2 :=
    (norm_exp_sub_one_sub_le' b hb1).trans (pow_le_pow_left₀ (norm_nonneg _) hbρ 2)
  have q2 : ‖a * (NormedSpace.exp b - 1)‖ ≤ ρ * (2 * ρ) :=
    (norm_mul_le _ _).trans (mul_le_mul haρ ((norm_exp_sub_one_le' b hb1).trans (by linarith))
      (norm_nonneg _) hρ0)
  have hexpb : ‖NormedSpace.exp b‖ ≤ 3 :=
    (norm_exp_le' b).trans ((Real.exp_le_exp.mpr hb1).trans
      ((Real.exp_one_lt_d9).le.trans (by norm_num)))
  have q3 : ‖(NormedSpace.exp a - 1 - a) * NormedSpace.exp b‖ ≤ ρ ^ 2 * 3 :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_exp_sub_one_sub_le' a ha1).trans
      (pow_le_pow_left₀ (norm_nonneg _) haρ 2)) hexpb (norm_nonneg _) (by positivity))
  have q4 : ‖NormedSpace.exp (a + b) - 1 - (a + b)‖ ≤ ρ ^ 2 :=
    (norm_exp_sub_one_sub_le' (a + b) hab1).trans (pow_le_pow_left₀ (norm_nonneg _) habρ 2)
  have hD : ‖NormedSpace.exp a * NormedSpace.exp b - NormedSpace.exp (a + b)‖ ≤ 7 * ρ ^ 2 := by
    rw [hid]
    have := norm_sub_le ((NormedSpace.exp b - 1 - b) + a * (NormedSpace.exp b - 1) +
      (NormedSpace.exp a - 1 - a) * NormedSpace.exp b) (NormedSpace.exp (a + b) - 1 - (a + b))
    have := norm_add_le ((NormedSpace.exp b - 1 - b) + a * (NormedSpace.exp b - 1))
      ((NormedSpace.exp a - 1 - a) * NormedSpace.exp b)
    have := norm_add_le (NormedSpace.exp b - 1 - b) (a * (NormedSpace.exp b - 1))
    nlinarith

  set M := Real.exp ρ with hMdef
  have hM0 : 0 ≤ M := (Real.exp_pos _).le
  have hS : ‖NormedSpace.exp a * NormedSpace.exp b‖ ≤ M := by
    refine (norm_mul_le _ _).trans ?_
    have := mul_le_mul (norm_exp_le' a) (norm_exp_le' b) (norm_nonneg _) (Real.exp_pos _).le
    rw [← Real.exp_add, hsum] at this
    exact this
  have hT : ‖NormedSpace.exp (a + b)‖ ≤ M := (norm_exp_le' _).trans (Real.exp_le_exp.mpr habρ)
  have hTk : NormedSpace.exp (a + b) ^ (m + 1) = NormedSpace.exp (A + B) := by
    rw [exp_pow_eqA, ha_def, hb_def, ← smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hkc,
      mul_inv_cancel₀ hkpos.ne', one_smul]
  have hmain := norm_pow_sub_pow_le' _ _ hM0 hS hT m
  rw [hTk] at hmain
  have hMm : M ^ m ≤ Real.exp r := by
    rw [hMdef, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [hρ, ← mul_assoc]
    have : (m : ℝ) * κ⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hkpos]
      linarith
    nlinarith
  have hfin : ((m : ℝ) + 1) * M ^ m * ‖NormedSpace.exp a * NormedSpace.exp b - NormedSpace.exp (a + b)‖ ≤
      7 * r ^ 2 * Real.exp r / κ := by
    have h1 : ((m : ℝ) + 1) * M ^ m * ‖NormedSpace.exp a * NormedSpace.exp b - NormedSpace.exp (a + b)‖ ≤
        κ * Real.exp r * (7 * ρ ^ 2) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hMm hkpos.le) hD (norm_nonneg _)
      positivity
    have h2 : κ * Real.exp r * (7 * ρ ^ 2) = 7 * r ^ 2 * Real.exp r / κ := by
      rw [hρ]
      field_simp
    linarith
  exact hmain.trans hfin
end PI.IwaMeasEx.Gauge.ZetaZeros
