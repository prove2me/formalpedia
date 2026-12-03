-- Prove2me | solution 1 for GlobalTheory.EndRosati.exists_gen_through
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:56:31.96169+00:00
-- url     : https://prove2.me/submissions/384d10c7-f1a5-49bf-a41d-7b4c2c261477

import Mathlib
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KTrivExternalTensorPowerLineBundle
import Definitions.hex_c0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TrivOnOfSubsingleton
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_89.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RosatiCubicalAdditive
import Definitions.hex_13.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCAndCoordCorrespond
import Definitions.hex_30.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocGenOfThickenings
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_46.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_of_gm
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.EndRosati
open GlobalTheory.CechPic
namespace GlobalTheory.EndRosati
theorem _root_.solution {X₁ X₂ E Y : Scheme.{0}} {L₁ : LB X₁} {L₂ : LB X₂} (h₁ : L₁.IsLB) (h₂ : L₂.IsLB)
    {F₁ : E ⟶ X₁} {F₂ : E ⟶ X₂} (w : LB.Iso (L₁.pull F₁) (L₂.pull F₂)) (hw : w.IsGen) {K : Type} [Fintype K]
    (φ : K → (Y ⟶ E)) (ε : K → ℤ) (a : LB.Gen (LB.LinComb L₁ (fun k => φ k ≫ F₁) ε)) (ha : a.IsGen) :
    ∃ t : LB.Gen (LB.LinComb L₂ (fun k => φ k ≫ F₂) ε), t.IsGen ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J) (N), Good L₂ z J → Good L₁ z N →
        val t r z J = (∏ k, gw w (r ≫ φ k) z (J ((r ≫ φ k) ≫ F₂)) (fun _ => N ((r ≫ φ k) ≫ F₁)) ^ ε k) *
          val a r z N := by
  have le : ∀ j : K → PUnit → L₁.ι, LB.wchart (L₁.pull F₁) φ j ≤
      LB.wchart L₁ (fun k => φ k ≫ F₁) (fun k => j k PUnit.unit) := fun j y hy =>
    Set.mem_iInter.2 fun k => (mem_pull (F := F₁) (x := φ k y)).1 (Set.mem_iInter.1 hy k)
  let a' : LB.Gen (LB.LinComb (L₁.pull F₁) φ ε) := ⟨fun j => res (le j) (a.s fun k => j k PUnit.unit)⟩
  have ha' : a'.IsGen := isGen_of_gm _ fun y j j' h h' => by
    refine (gm_res (𝟙 Y) y _ h _).trans ((gen_trans ha (𝟙 Y) y (le j h) (le j' h')).trans
      (congrArg₂ (· * ·) ?_ (gm_res (𝟙 Y) y _ h' _).symm))
    refine Finset.prod_congr rfl fun k _ => congrArg (· ^ ε k) (Eq.symm ?_)
    exact (gm_pull_g L₁ F₁ (𝟙 Y ≫ φ k) y (j k) (j' k) (Set.mem_iInter.1 h k) (Set.mem_iInter.1 h' k)).trans
      (by rw [Category.assoc])
  obtain ⟨t, ht, hv⟩ := exists_up ((isGen_iff w).1 hw) h₂ (LB.isLB_pull h₁ F₁) a' ha'
  refine ⟨t, ht, fun Z r z J N hJ hN => ?_⟩
  have m : r z ∈ LB.wchart (L₁.pull F₁) φ (fun k _ => N (r ≫ φ k ≫ F₁)) :=
    Set.mem_iInter.2 fun k => mem_pull.2 (hN (r ≫ φ k ≫ F₁))
  refine (hv Z r z _ _ (hJ.mem _ r) m).trans (congrArg₂ (· * ·) ?_ (gm_res r z _ m _))
  simp only [Geo.Tor.pw, Category.assoc]
end GlobalTheory.EndRosati
