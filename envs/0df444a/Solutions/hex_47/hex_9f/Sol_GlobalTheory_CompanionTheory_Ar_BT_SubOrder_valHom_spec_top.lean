-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.SubOrder.valHom_spec_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:44:15.517307+00:00
-- url     : https://prove2.me/submissions/23e33577-0240-41f5-892c-ef13bb54ab59

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_28.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegularStatement
import Definitions.hex_cb.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionIffSectionStatement
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_5b.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrder
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.SubOrder
namespace GlobalTheory.CompanionTheory.Ar.BT.SubOrder
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B)
    (h : ⊤ ≤ (Spec.map (CommRingCat.ofHom ψ)) ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens)) (r : A) :
    valHom (Spec.map (CommRingCat.ofHom ψ)) ⊤ h ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom r) = ψ r := by
  have e := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ)
  have e0 : (Spec.map (CommRingCat.ofHom ψ)).appLE ⊤ ⊤ h = (Spec.map (CommRingCat.ofHom ψ)).appTop :=
    Scheme.Hom.appLE_eq_app _
  have e1 : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (Spec.map (CommRingCat.ofHom ψ)).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of B)).hom = CommRingCat.ofHom ψ := by
    rw [← Category.assoc, ← e]
    simp
  have := congrArg (fun f => f.hom r) e1
  simp only [valHom, RingHom.comp_apply, e0]
  exact this
end GlobalTheory.CompanionTheory.Ar.BT.SubOrder
