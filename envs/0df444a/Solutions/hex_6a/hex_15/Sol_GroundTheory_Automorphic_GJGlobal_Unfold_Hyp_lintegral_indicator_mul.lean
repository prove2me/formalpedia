-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.lintegral_indicator_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:26:32.420343+00:00
-- url     : https://prove2.me/submissions/a428d0d8-cc5b-47b1-84be-1b7e1af620a2

import Mathlib
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
import Theorems.hex_6f.hex_bd.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_measurable_indicator_prod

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
theorem _root_.solution (h : Hyp ν u L D Λ E S) {H : G → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ X in D, ∫⁻ g, E.indicator 1 (u (-X) * g) * H g ∂μ ∂ν = ∫⁻ g, weight ν u D E g * H g ∂μ := by
  rw [lintegral_lintegral_swap ((h.measurable_indicator_prod.mul (hH.comp measurable_snd)).aemeasurable)]
  refine lintegral_congr fun g => ?_
  have hm : Measurable (fun X : V => E.indicator (1 : G → ℝ≥0∞) (u (-X) * g)) :=
    h.measurable_indicator_prod.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_mul_const _ hm]
  rfl
end GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
