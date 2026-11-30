-- Prove2me | solution 1 for PositivityTheory.Xgp.per_cell.inv_an
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:55:45.654833+00:00
-- url     : https://prove2.me/submissions/ae965cb7-b46c-4daf-a0ee-b69d11595f62

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_11.hex_17.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerCell

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.per_cell
namespace PositivityTheory.Xgp.per_cell
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (F : E → E) (a : E)
    (L : E →L[ℂ] E) (hF : AnalyticAt ℂ F a) (hL : HasFDerivAt F L a) (hi : Function.Injective L) :
    ∃ ψ : E → E, AnalyticAt ℂ ψ (F a) ∧ ψ (F a) = a ∧ (∀ᶠ y in 𝓝 (F a), F (ψ y) = y) ∧
      ∀ w, L (fderiv ℂ ψ (F a) w) = w := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  let L' : E ≃L[ℂ] E := (LinearEquiv.ofInjectiveEndo (L : E →ₗ[ℂ] E) hi).toContinuousLinearEquiv
  have hL' : HasFDerivAt F (L' : E →L[ℂ] E) a := by
    have : (L' : E →L[ℂ] E) = L := by ext w; rfl
    rwa [this]
  have hc : ContDiffAt ℂ ⊤ F a := hF.contDiffAt
  have hs := hc.hasStrictFDerivAt' hL' (by simp)
  refine ⟨hc.localInverse hL' (by simp), (hc.to_localInverse hL' (by simp)).analyticAt,
    hc.localInverse_apply_image hL' (by simp), hs.eventually_right_inverse, fun w => ?_⟩
  have h2 : HasFDerivAt (hc.localInverse hL' (by simp)) (L'.symm : E →L[ℂ] E) (F a) :=
    hs.to_localInverse.hasFDerivAt
  rw [h2.fderiv]
  exact L'.apply_symm_apply w
end PositivityTheory.Xgp.per_cell
