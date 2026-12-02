-- Prove2me | solution 1 for GlobalTheory.FJZero.setIntegral_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:07:56.815669+00:00
-- url     : https://prove2.me/submissions/3a599a3c-d9d1-4f60-98a7-c046f00f38f7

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
import Theorems.hex_ea.hex_33.Thm_GlobalTheory_FJZero_norm_expo
import Theorems.hex_0b.hex_a2.Thm_GlobalTheory_FJZero_expo_add
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_FJZero_expo_nsmul
import Theorems.hex_a7.hex_98.Thm_GlobalTheory_FJZero_continuous_expo
import Theorems.hex_2c.hex_46.Thm_GlobalTheory_FJZero_exists_expo_ne_one
import Theorems.hex_55.hex_85.Thm_GlobalTheory_FJZero_eq_zero_of_hasSum_pow
import Theorems.hex_18.hex_40.Thm_GlobalTheory_FJZero_setIntegral_add_right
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
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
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
theorem _root_.solution (L : AddSubgroup (Ψ → ℝ)) [Countable L] {D : Set (Ψ → ℝ)}
    (hD : IsAddFundamentalDomain L D volume) (hfin : volume D < ⊤) (f : (Ψ → ℝ) → ℂ)
    (hper : ∀ p ∈ L, ∀ s, f (s + p) = f s) {ι : Type*} [Countable ι] (A : ι → ℂ)
    (hA : Summable fun i => ‖A i‖) (ν : ι → Ψ → ℝ)
    (hs : ∀ s, HasSum (fun i => A i * expo (ν i) s) (f s)) (hν : ∀ i, A i ≠ 0 → ν i ≠ 0) :
    ∫ s in D, f s = 0 := by
  haveI : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hfin⟩
  obtain ⟨v, hv⟩ := exists_expo_ne_one ν
  have hint : ∀ i (c : ℂ), Integrable (fun s => c * expo (ν i) s) (volume.restrict D) := fun i c =>
    Integrable.of_bound (continuous_const.mul (continuous_expo _)).aestronglyMeasurable ‖c‖
      (Eventually.of_forall fun s => by rw [norm_mul, norm_expo, mul_one])
  set V : ℝ := (volume.restrict D).real Set.univ with hV
  have hJ : ∀ i, ‖∫ s in D, expo (ν i) s‖ ≤ V := fun i => by
    have := norm_integral_le_of_norm_le_const (μ := volume.restrict D) (f := expo (ν i)) (C := 1)
      (Eventually.of_forall fun s => (norm_expo _ _).le)
    rwa [one_mul] at this
  refine eq_zero_of_hasSum_pow (fun i => A i * ∫ s in D, expo (ν i) s) (fun i => expo (ν i) v) _
    ?_ (fun i => norm_expo _ _) (fun i hi => hv i (hν i (left_ne_zero_of_mul hi))) fun k => ?_
  · refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) (hA.mul_right V)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hJ i) (norm_nonneg _)
  · rw [← setIntegral_add_right L hD f hper (k • v)]
    have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict D)
      (F := fun i s => (A i * expo (ν i) v ^ k) * expo (ν i) s) (fun i => hint i _) (by
        simp only [norm_mul, norm_pow, norm_expo, one_pow, mul_one, integral_const, smul_eq_mul]
        exact hA.mul_left _)
    have e1 : (fun i => ∫ s in D, A i * expo (ν i) v ^ k * expo (ν i) s) =
        fun i => (A i * ∫ s in D, expo (ν i) s) * expo (ν i) v ^ k := by
      funext i
      rw [integral_const_mul]
      ring
    have e2 : (fun s => ∑' i, A i * expo (ν i) v ^ k * expo (ν i) s) = fun s => f (s + k • v) := by
      funext s
      rw [← (hs (s + k • v)).tsum_eq]
      refine tsum_congr fun i => ?_
      rw [expo_add, expo_nsmul]
      ring
    rw [e1, e2] at h
    exact h
end GlobalTheory.FJZero
