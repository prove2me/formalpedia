-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_BT_LiftHom_red__trans_b3b41956b720
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:32:13.603987+00:00
-- url     : https://prove2.me/submissions/fc08d598-0c67-4f3e-85bd-f95ba93fc781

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
import Theorems.hex_49.hex_7b.Thm_P2M_GlobalTheory_CompanionTheory_Ar_BT_LiftHom_red__fst_985e5a11c114
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_30.hex_c3.Thm_P2M_GlobalTheory_AdicColimit_thickMap___b1d818a36ff7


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
variable {R : Type} [CommRing R] (I : Ideal R)
variable (A : Type) [CommRing A] [Algebra R A]
namespace GlobalTheory.CompanionTheory.Ar.BT.LiftHom
theorem _root_.solution (e : ℕ) :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (map_le I A e))) ≫ redι I A (e + 1) =
      redι I A e ≫ thickMap R I e (specOver A) := by
  rw [← cancel_mono (thickι I (e + 1) (specOver A)), Category.assoc, Category.assoc, redι_fst, thickMap_ι,
    redι_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl
end GlobalTheory.CompanionTheory.Ar.BT.LiftHom
