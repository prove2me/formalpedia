-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinUnfold.iter_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:37.658222+00:00
-- url     : https://prove2.me/submissions/4b29bd5e-4dba-48eb-ad4e-749eaaeab497

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a3.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingIntegralBottomRow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinUnfold
open Ad3 Ad3.R
variable {K Z A X : Type*} [MeasurableSpace K] [MeasurableSpace Z] [MeasurableSpace A]
  [MeasurableSpace X] (m₁ : Measure K) (m₂ : Measure Z) (m₃ : Measure A) (m₄ : Measure X)
  [SFinite m₁] [SFinite m₂] [SFinite m₃] [SFinite m₄]
namespace GlobalTheory.CompanionTheory.RankinUnfold
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : K × Z × A × X → E) (hf : Integrable f (m₁.prod (m₂.prod (m₃.prod m₄)))) :
    ∫ p, f p ∂(m₁.prod (m₂.prod (m₃.prod m₄))) =
      ∫ κ, ∫ z, ∫ a, ∫ x, f (κ, z, a, x) ∂m₄ ∂m₃ ∂m₂ ∂m₁ := by
  rw [integral_prod _ hf]
  refine integral_congr_ae ?_
  filter_upwards [hf.prod_right_ae] with κ h1
  rw [integral_prod _ h1]
  refine integral_congr_ae ?_
  filter_upwards [h1.prod_right_ae] with z h2
  rw [integral_prod _ h2]
end GlobalTheory.CompanionTheory.RankinUnfold
