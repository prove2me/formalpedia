-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.LiftHom.lift_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:12:08.655481+00:00
-- url     : https://prove2.me/submissions/4525b761-425c-41b9-9cd7-5f470958190a

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_17.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPoints
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_77.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicColimitOfFactor
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AdicCompleteAlgebraLiftingUniqueStatement
import Definitions.hex_cc.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThickeningGroupHomExtends
import Theorems.hex_54.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_BT_LiftHom_scheme_lift
import Theorems.hex_1d.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_BT_LiftHom_isMonHom_of_comp_mono
import Theorems.hex_1e.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_BT_LiftHom_isMonHom_of_reductions
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d8.hex_82.Thm_GlobalTheory_AbelianImage_isMonHom_of_comp_mono
import Theorems.hex_c6.hex_3e.Thm_GlobalTheory_AdicColimit_thickMap_thickHom
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_12.hex_89.Thm_GlobalTheory_isMonHom_of_comp_mono
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.LiftHom
open GlobalTheory.AdicColimit
namespace GlobalTheory.CompanionTheory.Ar.BT.LiftHom
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R] (P Q P' Q' : Over (Spec (CommRingCat.of R))) [GrpObj P] [GrpObj Q] [GrpObj P'] [GrpObj Q'] [IsFinite P.hom] [IsFinite Q.hom] (jP : P ⟶ P') (jQ : Q ⟶ Q') [IsMonHom jP] [IsMonHom jQ] [Mono jQ] (φ : ∀ e, thickObj R I e P' ⟶ thickObj R I e Q'), (∀ e, IsMonHom (φ e)) → (∀ e, thickMap R I e P' ≫ (φ (e + 1)).left = (φ e).left ≫ thickMap R I e Q') → (∀ e, ∃ w : thickObj R I e P ⟶ thickObj R I e Q, w ≫ (Over.pullback (thick R I e)).map jQ = (Over.pullback (thick R I e)).map jP ≫ φ e) → ∃ c : P ⟶ Q, IsMonHom c ∧ ∀ e, (Over.pullback (thick R I e)).map (c ≫ jQ) = (Over.pullback (thick R I e)).map jP ≫ φ e := by
  intro R _ _ _ I _ P Q P' Q' _ _ _ _ _ _ jP jQ _ _ _ φ hφ hcomp hw
  choose w hw using hw
  have hmono : ∀ e, Mono ((Over.pullback (thick R I e)).map jQ) := fun e => inferInstance
  have hmonoL : ∀ e, Mono (thickHom I e jQ) := fun e => by
    have := hmono e
    exact inferInstanceAs (Mono ((Over.forget _).map ((Over.pullback (thick R I e)).map jQ)))
  have hwc : ∀ e, thickMap R I e P ≫ (w (e + 1)).left = (w e).left ≫ thickMap R I e Q := fun e => by
    have := hmonoL (e + 1)
    rw [← cancel_mono (thickHom I (e + 1) jQ), Category.assoc, Category.assoc, thickMap_thickHom]
    have h1 : (w (e + 1)).left ≫ thickHom I (e + 1) jQ =
        thickHom I (e + 1) jP ≫ (φ (e + 1)).left := congrArg (fun t => t.left) (hw (e + 1))
    have h2 : (w e).left ≫ thickHom I e jQ = thickHom I e jP ≫ (φ e).left := congrArg (fun t => t.left) (hw e)
    rw [h1, reassoc_of% h2, (reassoc_of% _root_.GlobalTheory.AdicColimit.thickMap_thickHom), hcomp]
  obtain ⟨c, hc, -⟩ := scheme_lift I P Q w hwc
  have hcj : ∀ e, (Over.pullback (thick R I e)).map (c ≫ jQ) = (Over.pullback (thick R I e)).map jP ≫ φ e :=
    fun e => by rw [Functor.map_comp, hc, hw]
  refine ⟨c, isMonHom_of_reductions I c fun e => ?_, hcj⟩
  have := hφ e
  have := hmono e
  have : IsMonHom ((Over.pullback (thick R I e)).map c ≫ (Over.pullback (thick R I e)).map jQ) := by
    rw [← Functor.map_comp, hcj]
    infer_instance
  exact isMonHom_of_comp_mono _ ((Over.pullback (thick R I e)).map jQ)
end GlobalTheory.CompanionTheory.Ar.BT.LiftHom
