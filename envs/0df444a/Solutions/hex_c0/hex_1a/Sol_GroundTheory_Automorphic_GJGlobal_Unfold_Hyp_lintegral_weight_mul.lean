-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.lintegral_weight_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:16:28.005375+00:00
-- url     : https://prove2.me/submissions/053f1633-2cda-4296-9f25-0388eb16b357

import Mathlib
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
import Theorems.hex_88.hex_d3.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_isFundamentalDomain
import Theorems.hex_47.hex_27.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_measurable_weight
import Theorems.hex_ce.hex_61.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_tsum_weight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G]
  {V : Type*} [AddCommGroup V] [MeasurableSpace V]
set_option linter.unusedSectionVars false
variable [MeasurableMul G] [MeasurableMul₂ G] [MeasurableAdd V] [MeasurableNeg V]
  {ν : Measure V} [ν.IsAddLeftInvariant] [ν.IsNegInvariant] [SFinite ν]
  {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ]
  {u : V → G} {L : AddSubgroup V} {D : Set V} {Λ : Subgroup G} {E : Set G} {S : G → V →+ V}
  [Countable Λ] [Countable L]
open GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
namespace GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
theorem _root_.solution (h : Hyp ν u L D Λ E S) {H : G → ℝ≥0∞} (hH : Measurable H)
    (hΛ : ∀ p ∈ Λ, ∀ g, H (p * g) = H g) :
    ∫⁻ g, weight ν u D E g * H g ∂μ = ν D * ∫⁻ g in E, H g ∂μ := by
  rw [(h.isFundamentalDomain (μ := μ)).lintegral_eq_tsum'', ← lintegral_tsum]
  · rw [← lintegral_const_mul _ hH]
    refine setLIntegral_congr_fun h.measurableSet_E (fun g _ => ?_)
    simp only [Subgroup.smul_def, smul_eq_mul]
    have : ∀ p : Λ, weight ν u D E (p * g) * H (p * g) = weight ν u D E (p * g) * H g :=
      fun p => by rw [hΛ p p.2 g]
    simp_rw [this]
    rw [ENNReal.tsum_mul_right, h.tsum_weight]
  · intro p
    exact ((h.measurable_weight.mul hH).comp (measurable_const_mul (p : G))).aemeasurable.restrict
end GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
