-- Prove2me | solution 1 for GlobalTheory.Ex.UnifModel.exists_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:34:44.859279+00:00
-- url     : https://prove2.me/submissions/a31182c1-6a3b-4c9e-b8fe-e8a449a15397

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_9f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteTorusExtensionOfModel
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtIsGtOfTorusExtension
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_89.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RangeSubsetAbLocusOfIsProper
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_94.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFinsetFactor
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPoints
import Theorems.hex_87.hex_c1.Thm_GlobalTheory_Ex_UnifModel_iso_pull
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnifModel
namespace GlobalTheory.Ex.UnifModel
theorem _root_.solution {S S' S'' : Scheme.{0}} {G : Over S} {B : Over S'} {A : Over S''} [GrpObj G] [GrpObj B] [GrpObj A]
    {f : S' ⟶ S} {g : S'' ⟶ S'} {a : A.left ⟶ G.left} {b : B.left ⟶ G.left} (ha : IsGrpPullback A G (g ≫ f) a)
    (hb : IsGrpPullback B G f b) {L : LB G.left} {M : LB B.left} {N : LB A.left} (hL : L.IsLB) (hM : M.IsLB)
    (hN : N.IsLB) (eN : LBIso N (L.pull a)) (eM : LBIso M (L.pull b)) :
    ∃ φ : A.left ⟶ B.left, IsGrpPullback A B g φ ∧ LBIso N (M.pull φ) ∧
      ∀ (u : A ⟶ A) (v : B ⟶ B) (w : G.left ⟶ G.left), u.left ≫ a = a ≫ w → v.left ≫ b = b ≫ w →
        u.left ≫ φ = φ ≫ v.left := by
  let φ := hb.1.lift a (A.hom ≫ g) (by rw [ha.1.w, Category.assoc])
  have h₁ : φ ≫ b = a := hb.1.lift_fst _ _ _
  have h₂ : φ ≫ B.hom = A.hom ≫ g := hb.1.lift_snd _ _ _
  refine ⟨φ, hb.cancel (by rw [h₁]; exact ha) h₂,
    eN.trans hN (pull_isLB hL _) (pull_isLB hM _) (iso_pull eM φ h₁.symm).symm, fun u v w hu hv => ?_⟩
  apply hb.1.hom_ext
  · rw [Category.assoc, h₁, hu, Category.assoc, hv, ← Category.assoc, h₁]
  · rw [Category.assoc, h₂, Category.assoc, Over.w, h₂, ← Category.assoc, Over.w]
end GlobalTheory.Ex.UnifModel
