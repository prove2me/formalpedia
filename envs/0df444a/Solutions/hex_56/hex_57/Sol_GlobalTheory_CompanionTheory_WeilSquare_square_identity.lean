-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSquare.square_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:26:35.885488+00:00
-- url     : https://prove2.me/submissions/73908f9d-c7ae-4fff-be97-bbabba2f74e4

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_38.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormIntegralFourierFactorization
import Theorems.hex_9c.hex_27.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_norm_add
import Theorems.hex_ea.hex_90.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_norm_algebraMap_eq_sq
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSquare
open GlobalTheory.CompanionTheory.WeilSB
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E]
  [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
namespace GlobalTheory.CompanionTheory.WeilSquare
theorem _root_.solution (a : Fˣ) (u z : E) :
    (a : F) * Algebra.norm F u + Algebra.trace F E (conj F E u * z) =
      (a : F) * Algebra.norm F (u + algebraMap F E ((a : F)⁻¹) * z) + -(Algebra.norm F z) / a := by
  have ha : (a : F) ≠ 0 := a.ne_zero
  have h1 : Algebra.trace F E (conj F E u * z) = Algebra.trace F E (u * conj F E z) := by
    rw [← trace_conj (K := F) (conj F E u * z), map_mul, conj_conj]
  have h2 : u * conj F E (algebraMap F E ((a : F)⁻¹) * z) =
      algebraMap F E ((a : F)⁻¹) * (u * conj F E z) := by
    rw [map_mul, conj_algebraMap]
    ring
  rw [norm_add (K := F) u, h2, trace_algebraMap_mul, h1, map_mul (Algebra.norm F), norm_algebraMap_eq_sq]
  field_simp
  ring
end GlobalTheory.CompanionTheory.WeilSquare
