-- Prove2me | solution 1 for GlobalTheory.FJZero.eq_zero_of_hasSum_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:04:16.56249+00:00
-- url     : https://prove2.me/submissions/f3f5a790-747b-4b00-a4a0-aec4d5d8349f

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_47.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivityHolds
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_0e.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalDecayHolds
import Definitions.hex_56.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealFlowPeriodsSpanEqTop
import Definitions.hex_ad.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodLatticeCountable
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MahlerCompactness
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField Complex MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.FD
open scoped Pointwise
open GlobalTheory GlobalTheory.FJZero
variable {Ψ : Type} [Fintype Ψ]
namespace GlobalTheory.FJZero
theorem _root_.solution {ι : Type*} (B z : ι → ℂ) (c : ℂ) (hB : Summable fun i => ‖B i‖)
    (hz : ∀ i, ‖z i‖ = 1) (hz1 : ∀ i, B i ≠ 0 → z i ≠ 1)
    (hs : ∀ k : ℕ, HasSum (fun i => B i * z i ^ k) c) : c = 0 := by
  let F : ℕ → ι → ℂ := fun N i => B i * (((N + 1 : ℕ) : ℂ)⁻¹ * ∑ k ∈ Finset.range (N + 1), z i ^ k)
  have hF : ∀ N, ∑' i, F N i = c := by
    intro N
    have h := (hasSum_sum (s := Finset.range (N + 1)) fun k _ => hs k).mul_left
      (((N + 1 : ℕ) : ℂ)⁻¹)
    have hN : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN,
      one_mul] at h
    rw [← h.tsum_eq]
    refine tsum_congr fun i => ?_
    simp only [F]
    rw [← Finset.mul_sum]
    ring
  have hlim : Tendsto (fun N => ∑' i, F N i) atTop (𝓝 (∑' _ : ι, (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence hB (fun i => ?_) (Eventually.of_forall fun N i => ?_)
    · by_cases hi : B i = 0
      · simp [F, hi]
      have h1 := hz1 i hi
      have hd : 0 < ‖z i - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have ht : Tendsto (fun N : ℕ => ‖B i‖ * (2 / ‖z i - 1‖) * (1 / ((N : ℝ) + 1))) atTop
          (𝓝 (‖B i‖ * (2 / ‖z i - 1‖) * 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
      rw [mul_zero] at ht
      refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) ht
      simp only [F]
      rw [geom_sum_eq h1, norm_mul, norm_mul, norm_inv, norm_div, Complex.norm_natCast]
      have h2 : ‖z i ^ (N + 1) - 1‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, hz, one_pow, norm_one]
        norm_num
      push_cast
      rw [one_div, mul_assoc, mul_comm (2 / _)]
      gcongr
    · simp only [F]
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have h2 : ‖∑ k ∈ Finset.range (N + 1), z i ^ k‖ ≤ ((N + 1 : ℕ) : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        simp [norm_pow, hz]
      have h3 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have h4 : ((N + 1 : ℕ) : ℝ)⁻¹ * ‖∑ k ∈ Finset.range (N + 1), z i ^ k‖ ≤ 1 := by
        rw [inv_mul_le_iff₀ h3, mul_one]
        exact h2
      exact mul_le_of_le_one_right (norm_nonneg _) h4
  simp only [hF, tsum_zero] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim
end GlobalTheory.FJZero
