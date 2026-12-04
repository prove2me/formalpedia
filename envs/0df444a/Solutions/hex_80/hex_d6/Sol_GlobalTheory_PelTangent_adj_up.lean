-- Prove2me | solution 1 for GlobalTheory.PelTangent.adj_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:30:28.693179+00:00
-- url     : https://prove2.me/submissions/adbb5deb-41ee-456b-a131-b0cda2be6e1e

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapePrimitivityPullbackDescent
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_5e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancel
import Definitions.hex_9a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsKsMatrixStatement
import Definitions.hex_c5.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelAbelianSchemeConstOverDualNumbers
import Definitions.hex_82.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTypeLe
import Definitions.hex_cb.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAdaptedLieBasis
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TangentLeDim
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_28.hex_2f.Thm_GlobalTheory_ShapePull_iso_cubeLB_pull
import Theorems.hex_07.hex_43.Thm_GlobalTheory_ShapePull_iso_up
import Theorems.hex_a9.hex_ca.Thm_GlobalTheory_ShapePull_push_comp
import Theorems.hex_27.hex_ee.Thm_GlobalTheory_ShapePull_push_fst
import Theorems.hex_1f.hex_65.Thm_GlobalTheory_ShapePull_push_snd
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.PelTangent
open GlobalTheory.ShapePull
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G'] {f : S' ⟶ S} {φ : G'.left ⟶ G.left}
namespace GlobalTheory.PelTangent
theorem _root_.solution [IsCommMonObj G] [IsCommMonObj G'] (h : IsGrpPullback G' G f φ) {L : LB G.left} {L' : LB G'.left}
    (hL : L.IsLB) (hL' : L'.IsLB) (H : LBIso L' (L.pull φ)) {w v : G ⟶ G} {w' v' : G' ⟶ G'}
    (hw : w'.left ≫ φ = φ ≫ w.left) (hv : v'.left ≫ φ = φ ≫ v.left)
    (A : LBIso (cubeLB G ![fst G G ≫ w, snd G G] L) (cubeLB G ![fst G G, snd G G ≫ v] L)) :
    LBIso (cubeLB G' ![fst G' G' ≫ w', snd G' G'] L') (cubeLB G' ![fst G' G', snd G' G' ≫ v'] L') :=
  iso_up (DVR.linComb_isLB _ hL _ _) (DVR.linComb_isLB _ hL _ _) (DVR.linComb_isLB _ hL' _ _)
    (DVR.linComb_isLB _ hL' _ _) (iso_cubeLB_pull h _ H (push_comp h _ (push_fst h) hw) (push_snd h))
    (iso_cubeLB_pull h _ H (push_fst h) (push_comp h _ (push_snd h) hv)) A
end GlobalTheory.PelTangent
