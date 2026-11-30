-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.Free.regular_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:51:38.725239+00:00
-- url     : https://prove2.me/submissions/714367bc-8a4b-4f79-b449-582a5137c04f

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
import Definitions.hex_26.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GenericComplexPoint
import Definitions.hex_19.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightIdentityStatement
import Definitions.hex_f0.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginDegreeCountStatement
import Definitions.hex_2b.hex_38.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginDegreeCountAltBis
import Definitions.hex_7c.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightComparisonStatement
import Definitions.hex_c7.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightComparisonShiftStatement
import Definitions.hex_0f.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginMultiplicityBoundStatement
import Definitions.hex_e6.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalMultihomogQuotientExistsStatement
import Definitions.hex_5d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginWeightFree
import Theorems.hex_b8.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Small_Free_rpow_third_le
import Theorems.hex_b8.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_Small_Free_exists_mul_log_le
import Theorems.hex_6e.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_Small_Free_exists_eps_small
import Theorems.hex_4a.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_Small_Free_scale_le
import Theorems.hex_ea.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Small_Free_exp_one_le_rW
import Theorems.hex_99.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Small_Free_abs_ph_le
import Theorems.hex_2d.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_Small_Free_phT_sub_ph_bound
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Small.Fund
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.Free
variable {e : ℕ} {σ : Type}
namespace GlobalTheory.CompanionTheory.Ar.Small.Free
theorem _root_.solution [Fintype σ] (S : PB.AnSys e σ) (n : σ → ℝ) (lE : S.X → ℝ) (ε CE abelian₂ : ℝ) (hε : 0 < ε)
    (ht₀ : 0 < S.t₀) (hE : ∀ y ∈ S.open', lE y ≤ -ε * rW S.L S.s y + CE) :
    ∃ C' s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s ≤ s₀ → ∀ c : σ → ℝ, ∑ a, |c a| ≤ abelian₂ → ∀ y ∈ S.open',
      s * lE y + ∑ a, c a * S.phT a (Real.exp (-(s ^ 2)⁻¹)) y - ∑ a, (c a + s * n a) * S.ph a y ≤ C' * s := by
  set M : ℝ := (∑ a, |n a|) * |S.C₅| with hM
  have hM0 : 0 ≤ M := mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
  obtain ⟨K, hK⟩ := exists_mul_log_le M ε hM0 hε
  obtain ⟨s₁, hs₁, hsm⟩ := exists_eps_small |abelian₂| S.C (ε / 2) (abs_nonneg _) (by positivity)
  refine ⟨CE + K + 3 * |abelian₂|, min s₁ (min 1 (1 / (|Real.log S.t₀| + 1))),
    lt_min hs₁ (lt_min one_pos (by positivity)), ?_⟩
  intro s hs hsle c hc y hy
  have hsA : s ≤ s₁ := hsle.trans (min_le_left _ _)
  have hsB : s ≤ 1 := hsle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsC : s ≤ 1 / (|Real.log S.t₀| + 1) := hsle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht : Real.exp (-(s ^ 2)⁻¹) ≤ S.t₀ := scale_le ht₀ hs hsB hsC
  have ht0 : 0 < Real.exp (-(s ^ 2)⁻¹) := Real.exp_pos _
  set t := Real.exp (-(s ^ 2)⁻¹) with htdef
  set r := rW S.L S.s y with hr
  have hr0 : 0 < r := lt_of_lt_of_le (Real.exp_pos 1) (exp_one_le_rW S y)
  set Er : ℝ := t ^ ((1 : ℝ) / 3) + |epsT S.C t| * r with hEr
  have hEr0 : 0 ≤ Er := by positivity

  have h1 : ∑ a, c a * (S.phT a t y - S.ph a y) ≤ |abelian₂| * Er := by
    have h2 : ∑ a, c a * (S.phT a t y - S.ph a y) ≤ ∑ a, |c a| * Er := by
      refine Finset.sum_le_sum fun a _ => ?_
      obtain ⟨h3, h4⟩ := phT_sub_ph_bound S a ht0 ht hy
      calc c a * (S.phT a t y - S.ph a y) ≤ |c a| * (S.phT a t y - S.ph a y) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h3
        _ ≤ |c a| * Er := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    rw [← Finset.sum_mul] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (hc.trans (le_abs_self _)) hEr0)

  have h5 : -∑ a, n a * S.ph a y ≤ M * Real.log r := by
    rw [← Finset.sum_neg_distrib, hM, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    have h6 := abs_ph_le S a hy
    calc -(n a * S.ph a y) ≤ |n a * S.ph a y| := neg_le_abs _
      _ = |n a| * |S.ph a y| := abs_mul _ _
      _ ≤ |n a| * (|S.C₅| * Real.log r) := mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
      _ = |n a| * |S.C₅| * Real.log r := by ring
  have h7 := hK r hr0
  have h8 := hE y hy
  have h9 : ∑ a, c a * S.phT a t y - ∑ a, (c a + s * n a) * S.ph a y =
      ∑ a, c a * (S.phT a t y - S.ph a y) - s * ∑ a, n a * S.ph a y := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h10 := rpow_third_le hs hsB
  have h11 := hsm s hs hsA
  have h12 : |abelian₂| * t ^ ((1 : ℝ) / 3) ≤ |abelian₂| * (3 * s) :=
    mul_le_mul_of_nonneg_left h10 (abs_nonneg _)
  have h13 : |abelian₂| * |epsT S.C t| * r ≤ ε / 2 * s * r := mul_le_mul_of_nonneg_right h11 hr0.le
  have h14 : s * lE y ≤ s * (-ε * r + CE) := mul_le_mul_of_nonneg_left h8 hs.le
  have h15 : s * -∑ a, n a * S.ph a y ≤ s * (ε / 2 * r + K) :=
    mul_le_mul_of_nonneg_left (h5.trans h7) hs.le
  have h16 : |abelian₂| * Er = |abelian₂| * t ^ ((1 : ℝ) / 3) + |abelian₂| * |epsT S.C t| * r := by
    rw [hEr]; ring
  nlinarith
end GlobalTheory.CompanionTheory.Ar.Small.Free
