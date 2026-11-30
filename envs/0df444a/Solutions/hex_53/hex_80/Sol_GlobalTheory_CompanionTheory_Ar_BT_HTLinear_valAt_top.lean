-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.HTLinear.valAt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:52:18.806279+00:00
-- url     : https://prove2.me/submissions/c79c90e7-bb6b-4c2d-8bc0-0dac7222733e

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_b4.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicativeStatement
import Definitions.hex_74.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionTangentFunctional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.HTLinear
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.BT.HTLinear
theorem _root_.solution {B : Type} [CommRing B] {X : Scheme.{0}} (v : Spec (CommRingCat.of B) ⟶ X) (s : Γ(X, ⊤)) :
    valAt v ⊤ le_top s = (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom (v.appTop.hom s) := by
  rfl
end GlobalTheory.CompanionTheory.Ar.BT.HTLinear
