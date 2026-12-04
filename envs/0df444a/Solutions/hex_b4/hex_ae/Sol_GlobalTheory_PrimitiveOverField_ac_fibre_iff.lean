-- Prove2me | solution 1 for GlobalTheory.PrimitiveOverField.ac_fibre_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T12:20:49.903786+00:00
-- url     : https://prove2.me/submissions/9b2452aa-4e41-4a19-9da6-5d53a7f77366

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
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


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
variable {K : Type} [Field K] {A Z : Scheme.{0}} {g : A ⟶ Spec (CommRingCat.of K)} {p q : Z ⟶ A}
  {R : Type} [CommRing R] {t : Spec (CommRingCat.of R) ⟶ A} {Y : Scheme.{0}} {π : Y ⟶ Z}
  {f : Y ⟶ Spec (CommRingCat.of R)} {F : LB Z}
namespace GlobalTheory.PrimitiveOverField
theorem _root_.solution (hpq : IsPullback p q g g) (hπ : IsPullback π f p t) (hF : F.IsLB) (χ : R →+* K)
    (hχ : (Spec.map (CommRingCat.ofHom χ) ≫ t) ≫ g = 𝟙 _) (s : A ⟶ Z)
    (hp : s ≫ p = g ≫ Spec.map (CommRingCat.ofHom χ) ≫ t) (hq : s ≫ q = 𝟙 A)
    {Y₀ : Scheme.{0}} {π₀ : Y₀ ⟶ Y} {f₀ : Y₀ ⟶ Spec (CommRingCat.of K)}
    (h₀ : IsPullback π₀ f₀ f (Spec.map (CommRingCat.ofHom χ))) :
    Ac f₀ ((F.pull π).pull π₀) ↔ Ac g (F.pull s) := by
  have h₁ := (h₀.paste_horiz hπ).paste_horiz hpq.flip
  rw [hχ] at h₁
  have : IsIso ((π₀ ≫ π) ≫ q) := h₁.isIso_fst_of_isIso
  have w : ((π₀ ≫ π) ≫ q) ≫ g = f₀ := h₁.w.trans (Category.comp_id _)
  have e : ((π₀ ≫ π) ≫ q) ≫ s = π₀ ≫ π := by
    refine hpq.hom_ext ?_ ?_
    · rw [Category.assoc, hp, ← Category.assoc, w]
      exact (h₀.paste_horiz hπ).w.symm
    · rw [Category.assoc, hq, Category.comp_id]
  have hc : CechPic.pull ((π₀ ≫ π) ≫ q) (cls _ (pull_isLB hF s)) = cls _ (pull_isLB (pull_isLB hF π) π₀) := by
    rw [cls_pull hF, cls_pull (pull_isLB hF π), cls_pull hF, ← pull_comp, ← pull_comp, e]
  refine ⟨fun H => H.of_iso (pull_isLB (pull_isLB hF π) π₀) (pull_isLB hF s)
    (inv ((π₀ ≫ π) ≫ q)) ?_ ?_, fun H => H.of_iso _ _ _ w hc⟩
  · rw [← w, IsIso.inv_hom_id_assoc]
  · rw [← hc, ← pull_comp, IsIso.inv_hom_id, pull_id]
end GlobalTheory.PrimitiveOverField
