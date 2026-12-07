-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilPush.continuous_normUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:36:22.424841+00:00
-- url     : https://prove2.me/submissions/2b62dd53-7dd4-47fa-a4a7-db0f2d02e2b6

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_a6.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonNormGaussIntegralSign
import Theorems.hex_b8.hex_84.Thm_GlobalTheory_CompanionTheory_WeilSB_continuous_norm_of
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.coe_normUnits



set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilPush
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E]
  [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
namespace GlobalTheory.CompanionTheory.WeilPush
theorem _root_.solution (h : Continuous (algebraMap F E)) : Continuous (normUnits F E) := by
  have hN := GlobalTheory.CompanionTheory.WeilSB.continuous_norm_of (F := F) (E := E) h
  rw [Units.continuous_iff]
  refine ⟨?_, ?_⟩
  · have e : (Units.val ∘ (normUnits F E) : Eˣ → F) = fun x : Eˣ => Algebra.norm F (x : E) :=
      funext fun x => coe_normUnits x
    rw [e]
    exact hN.comp Units.continuous_val
  · have e : (fun x : Eˣ => (((normUnits F E x)⁻¹ : Fˣ) : F)) =
        fun x : Eˣ => Algebra.norm F ((x⁻¹ : Eˣ) : E) := funext fun x => by
      rw [← map_inv, coe_normUnits]
    show Continuous (fun x : Eˣ => (((normUnits F E x)⁻¹ : Fˣ) : F))
    rw [e]
    exact hN.comp (Units.continuous_val.comp continuous_inv)
end GlobalTheory.CompanionTheory.WeilPush
