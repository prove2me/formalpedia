-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_chartMonoZ_add_c55c5371dabc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T02:28:20.131002+00:00
-- url     : https://prove2.me/submissions/39047920-a305-411c-b6c3-5d6d71ec4b50

import Mathlib
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Definitions.hex_60.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionChart
import Theorems.hex_ae.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_chartPow_ne_zero_53c4f1e3f5a9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChartSection
open FlagBundleSectionForms (chartPow chartPow_ne_zero)
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {N M M' : ℕ} {E : Type} [AddCommGroup E] [Module Ω E]
  {Φ : Type} [Field Φ] [Algebra Ω Φ] [Algebra O Φ] [IsScalarTower O Ω Φ]
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChartSection
theorem _root_.solution (c : ∀ k, ι k) (α β : K → ℕ) :
    chartMonoZ O M M' c (α + β) = chartMonoZ O M M' c α * chartMonoZ O M M' c β := by
  unfold chartMonoZ
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Pi.add_apply, pow_add]
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChartSection
