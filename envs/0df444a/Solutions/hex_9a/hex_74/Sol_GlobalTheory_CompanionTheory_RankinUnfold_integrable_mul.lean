-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinUnfold.integrable_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:24.12148+00:00
-- url     : https://prove2.me/submissions/f05161e1-7443-4bd1-98d5-7b9138830291

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a3.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingIntegralBottomRow
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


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
variable {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
namespace GlobalTheory.CompanionTheory.RankinUnfold
theorem _root_.solution (a b : Ω → ℂ) (m : Ω → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hm : Measurable m) (hm0 : ∀ ω, 0 ≤ m ω)
    (hfin : ∫⁻ ω, ‖a ω‖ₑ * ‖b ω‖ₑ * ENNReal.ofReal (m ω) ∂ρ < ∞) :
    Integrable (fun ω => a ω * b ω * (m ω : ℂ)) ρ := by
  refine ⟨((ha.mul hb).mul (Complex.measurable_ofReal.comp hm)).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (le_of_eq ?_) hfin
  refine lintegral_congr fun ω => ?_
  rw [enorm_mul, enorm_mul, ← ofReal_norm (m ω : ℂ), Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hm0 ω)]
end GlobalTheory.CompanionTheory.RankinUnfold
