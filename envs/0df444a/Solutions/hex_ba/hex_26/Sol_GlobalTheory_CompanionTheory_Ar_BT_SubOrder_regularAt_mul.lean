-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.SubOrder.regularAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:53:25.35931+00:00
-- url     : https://prove2.me/submissions/50a1d0f7-2a27-4b4a-aa8c-a8600ea4b58e

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_28.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegularStatement
import Definitions.hex_cb.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionIffSectionStatement
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_5b.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrder
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_valHom_apply
import Theorems.hex_9e.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_valHom_congr
import Theorems.hex_f1.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_valHom_appLE
import Theorems.hex_47.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_valHom_spec_top
import Theorems.hex_36.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_BT_RegDenom_valHom_apply
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_27.hex_fa.Thm_PositivityTheory_HtPt_Unc_valHom_apply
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
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.BT.SubOrder
theorem _root_.solution (Γ : QFGroup R T) (d : R) {f : T → FractionRing R} {g : Γ.G.left} (h : Γ.RegularAt f g) :
    Γ.RegularAt (fun t => algebraMap R _ d * f t) g := by
  obtain ⟨V, hg, s, hs⟩ := h
  have e : V ≤ Γ.G.hom ⁻¹ᵁ ⊤ := by simp
  refine ⟨V, hg, (Γ.G.hom.appLE ⊤ V e).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom d) * s, fun t ht => ?_⟩
  rw [← valHom_apply, map_mul, valHom_apply _ _ _ s, hs t ht]
  congr 1
  have e2 : (Γ.pt t).left ≫ Γ.G.hom = Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) :=
    Over.w (Γ.pt t)
  have h2 : ⊤ ≤ ((Γ.pt t).left ≫ Γ.G.hom) ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens) := by simp
  have h3 : ⊤ ≤ (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))) ⁻¹ᵁ
    (⊤ : (Spec (CommRingCat.of R)).Opens) := by simp
  rw [valHom_appLE _ _ e ht h2, valHom_congr e2 _ h2 h3, valHom_spec_top]
end GlobalTheory.CompanionTheory.Ar.BT.SubOrder
