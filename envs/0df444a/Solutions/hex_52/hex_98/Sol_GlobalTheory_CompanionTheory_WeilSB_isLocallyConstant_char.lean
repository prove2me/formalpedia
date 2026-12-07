-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSB.isLocallyConstant_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:24:39.386847+00:00
-- url     : https://prove2.me/submissions/6598b404-86b7-421f-8b78-ec19fb6d2a76

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Theorems.hex_ca.hex_30.Thm_GroundTheory_LocalField_isLocallyConstant_of_add_valBall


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
namespace GlobalTheory.CompanionTheory.WeilSB
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {χ : AddChar F Circle} (hχ : Continuous χ) (hχ1 : χ ≠ 1) :
    IsLocallyConstant (fun x => (χ x : ℂ)) :=
  isLocallyConstant_of_add_valBall (N := addCharConductor χ) fun x h hh => by
    rw [AddChar.map_add_eq_mul, isTrivialOn_addCharConductor hχ hχ1 h hh, mul_one]
end GlobalTheory.CompanionTheory.WeilSB
