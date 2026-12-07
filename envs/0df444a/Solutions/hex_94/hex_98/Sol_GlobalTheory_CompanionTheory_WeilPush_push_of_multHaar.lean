-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilPush.push_of_multHaar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:46:21.766357+00:00
-- url     : https://prove2.me/submissions/7e0f75a4-a400-4b36-9a7c-36e3bda539cf

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_a6.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonNormGaussIntegralSign
import Theorems.hex_33.hex_09.Thm_GlobalTheory_CompanionTheory_WeilPush_haar_identity
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilPush
namespace GlobalTheory.CompanionTheory.WeilPush
theorem _root_.solution
    (H : ∀ (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      [MeasurableSpace F] [BorelSpace F] [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
      [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E]
      [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)], Continuous (algebraMap F E) → ∀ a : Fˣ, a ∉ (normUnits F E).range → ∃ κ : NNReal,
      (multHaar E).map (normUnits F E) + (multHaar E).map (fun x => a * normUnits F E x) = κ • multHaar F) :
    ∀ (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      [MeasurableSpace F] [BorelSpace F] [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
      [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E]
      [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)], Continuous (algebraMap F E) → ∀ a : Fˣ, a ∉ (normUnits F E).range → ∃ κ : ENNReal, κ ≠ ⊤ ∧ ∀ S : Set F, MeasurableSet S →
      haarIntegers E ((Algebra.norm F : E → F) ⁻¹' S) + (modulus (a : F) : ENNReal) * haarIntegers E ((fun u : E => (a : F) * Algebra.norm F u) ⁻¹' S) = κ * haarIntegers F S := by
  intro F E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcont a ha
  obtain ⟨κ₀, hκ⟩ := H F E hcont a ha
  have hE0 := multHaarConst_ne_zero (K := E)
  have hEt := multHaarConst_ne_top (K := E)
  refine ⟨(multHaarConst E)⁻¹ * ((κ₀ : ENNReal) * multHaarConst F), ?_, fun S hS => ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hE0)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top multHaarConst_ne_top)
  · have key := haar_identity (F := F) (E := E) hcont a κ₀ hκ hS
    rw [mul_assoc, ← key, ← mul_assoc, ENNReal.inv_mul_cancel hE0 hEt, one_mul]
end GlobalTheory.CompanionTheory.WeilPush
