-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSB.rW_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:24:40.800482+00:00
-- url     : https://prove2.me/submissions/e54e4bd5-e39f-4a4e-9219-811167c2a996

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Theorems.hex_f6.hex_5a.Thm_GroundTheory_LocalField_trace_algebraMap_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSB
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E]
  [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
namespace GlobalTheory.CompanionTheory.WeilSB
theorem _root_.solution (χ : AddChar F Circle) (μ : Measure E) (lam : ℂ) {a b c d : F} (hc : c ≠ 0)
    (Φ : E → ℂ) (z : E) :
    rW χ (conj F E) μ lam a b c d Φ z =
      (lam * nsg E (-c) * (((modulus c : ℝ)⁻¹ : ℝ) : ℂ)) * ((χ (a * Algebra.norm F z / c) : ℂ) *
        localFourier μ (chE E χ) (fun u => (χ (d * Algebra.norm F u / c) : ℂ) * Φ u)
          (algebraMap F E (-c⁻¹) * conj F E z)) := by
  rw [rW, if_neg hc]
  congr 1
  rw [localFourier, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have e : (a * Algebra.norm F z + d * Algebra.norm F u - Algebra.trace F E (conj F E z * u)) / c =
      a * Algebra.norm F z / c + (d * Algebra.norm F u / c +
        Algebra.trace F E (u * (algebraMap F E (-c⁻¹) * conj F E z))) := by
    have h : u * (algebraMap F E (-c⁻¹) * conj F E z) = algebraMap F E (-c⁻¹) * (conj F E z * u) := by
      ring
    rw [h, trace_algebraMap_mul]
    field_simp
    ring
  show (χ _ : ℂ) * Φ u = (χ _ : ℂ) * ((χ _ : ℂ) * Φ u *
    (χ (Algebra.trace F E (u * (algebraMap F E (-c⁻¹) * conj F E z))) : ℂ))
  rw [e, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  push_cast
  ring
end GlobalTheory.CompanionTheory.WeilSB
