-- Prove2me | solution 1 for GlobalTheory.PrimitiveOverField.not_ac_of_cls_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:29:41.272686+00:00
-- url     : https://prove2.me/submissions/9b955f23-45d3-441e-9669-036f44d35628

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_bf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_VeryAmpleByOfRelAmple
import Definitions.hex_db.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBPullIsoOfIsOpenImmersion
import Definitions.hex_4e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBallQuotientEqSumMulFdeg
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinAffineCover
import Definitions.hex_fa.hex_96.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CechComplexAcyclicPrimitiveNontrivialAlgClosedStatement
import Definitions.hex_8b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LineBundleProductAcyclicOfAffineBaseAcyclicStatement
import Definitions.hex_aa.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SubsingletonOfForallIsMaximalSmulEqZero
import Definitions.hex_f6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPointPrimitiveBundleEqTranslatePpav
import Theorems.hex_e2.hex_dd.Thm_GlobalTheory_PrimitiveOverField_Ac_of_iso
import Theorems.hex_e5.hex_94.Thm_GlobalTheory_AbLaw_triv_trivLB
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_70.hex_25.Thm_GlobalTheory_PicZeroVan_exists_fin_affine_cover
import Theorems.hex_5d.hex_25.Thm_GlobalTheory_PrimVan_exists_fin_affine_cover
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PrimitiveOverField
open GlobalTheory.CechPic
namespace GlobalTheory.PrimitiveOverField
theorem _root_.solution {R : Type} [CommRing R] {Y : Scheme.{0}} [CompactSpace Y] [Nonempty Y]
    (f : Y ⟶ Spec (CommRingCat.of R)) {M : LB Y} (hM : M.IsLB) (h : cls M hM = 0) : ¬ Ac f M := by
  intro H
  have hO := Inh.trivLB_isLB Y
  have H' : Ac f (Inh.trivLB Y) := H.of_iso hM hO (𝟙 Y) (Category.id_comp _)
    (by rw [pull_id, h]; exact ((cls_eq_zero_iff hO).2 (triv_trivLB Y)).symm)
  obtain ⟨n, D, hD, hc⟩ := PrimVan.exists_fin_affine_cover Y
  have h0 := H' _ D hD hc 0
  rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton] at h0
  have h1 : Subsingleton Γ(Y, ⊤) := ((PrimVan.homologyZeroEquiv f _ hc).toEquiv.trans
    ((SecOnR.of f _ ⊤).symm.toEquiv.trans (secOnTrivEquiv ⊤).toEquiv)).symm.subsingleton
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.arbitrary Y, trivial⟩⟩
  exact false_of_nontrivial_of_subsingleton Γ(Y, ⊤)
end GlobalTheory.PrimitiveOverField
