-- Prove2me | solution 1 for GlobalTheory.LevelCoverCompare.ptOver_iff_middle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:28:31.831098+00:00
-- url     : https://prove2.me/submissions/4a0be17b-f086-48dd-a30a-77ad9d905d9e

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_93.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_DeltaDatumCombinedCoefficient
import Definitions.hex_0c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdmissibleFalseIffFirstInvariant
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricLiftsOfFrames
import Theorems.hex_df.hex_a5.Thm_GlobalTheory_LevelCoverCompare_mem_sq
import Theorems.hex_71.hex_ef.Thm_GlobalTheory_LevelCoverCompare_fin_one_eq
import Theorems.hex_00.hex_b0.Thm_GlobalTheory_LevelCoverCompare_gs_secMaps
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_c6.hex_c0.Thm_GlobalTheory_EndDivisible_gs_appLE
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_MulFinite_gs_appLE
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_fb.hex_62.Thm_GlobalTheory_SecGlue_gs_appLE
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e8.hex_c7.Thm_GlobalTheory_VeryAmplePow_gs_appLE
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelCoverCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LevelSpanSeparation hiding zetaM
open GlobalTheory.IndefiniteRowSideFullHecke.DeltaDatumCombinedCoefficient
attribute [local instance] Over.cartesianMonoidalCategory
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {q : Y ⟶ X} {q' : Y' ⟶ X'} {pm : Y' ⟶ Y}
namespace GlobalTheory.LevelCoverCompare
theorem _root_.solution (h : pm ≫ q = q' ≫ F) (w : LB.Iso L' (L.pull F))
    (s' : LB.Sec (LB.LinComb L' (K := Fin 1) (fun _ => q') (fun _ => 1)))
    (s : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => q) (fun _ => 1))) :
    PtOver w pm 1 s' s ↔ ∃ t : LB.Sec (LB.LinComb (L.pull F) (K := Fin 1) (fun _ => q') (fun _ => 1)),
      SecMaps (LB.linCombIso w (K := Fin 1) (fun _ => q') (fun _ => 1)) s' t ∧
      ∀ (i : Fin 1 → L.ι) (e : (LB.LinComb (L.pull F) (K := Fin 1) (fun _ => q') (fun _ => 1)).U (fun _ _ => i 0) ≤
          pm ⁻¹ᵁ (LB.LinComb L (K := Fin 1) (fun _ => q) (fun _ => 1)).U i),
        (pm.appLE _ _ e).hom (s.f i) = t.f (fun _ _ => i 0) := by
  have le : ∀ J : Fin 1 → PUnit → L.ι, LB.wchart (L.pull F) (fun _ : Fin 1 => q') J ≤
      pm ⁻¹ᵁ LB.wchart L (fun _ : Fin 1 => q) (fun _ => J 0 PUnit.unit) :=
    fun J y hy => (mem_sq h y _).2 (mem_pull.1 (Set.mem_iInter.1 hy 0))
  constructor
  · intro H
    refine ⟨⟨fun J => (pm.appLE _ _ (le J)).hom (s.f fun _ => J 0 PUnit.unit), fun J J' => fn_ext fun y hy => ?_⟩,
      ?_, ?_⟩
    · have a := le J hy.1
      have a' := le J' hy.2
      refine (gs_res _ y _ hy _).trans ((gs_appLE pm _ _ _ _ y hy.1 _).trans ((gs_compat s _ y a a').trans
        (Eq.symm ((gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·) ((gs_unit _ y _ hy _).trans (congrArg Units.val ?_))
          ((gs_res _ y _ hy _).trans (gs_appLE pm _ _ _ _ y hy.2 _)))))))
      refine (gm_linComb (L.pull F) (fun _ : Fin 1 => q') (fun _ => 1) (𝟙 _) y J J' hy.1 hy.2).trans (Eq.trans ?_
        (gm_linComb L (fun _ : Fin 1 => q) (fun _ => 1) (𝟙 _ ≫ pm) y _ _ a a').symm)
      rw [Fin.prod_univ_one, Fin.prod_univ_one, Category.assoc, h, ← Category.assoc]
      exact congrArg (· ^ (1 : ℤ)) (gm_pull_g L F _ y _ _ (Set.mem_iInter.1 hy.1 0) (Set.mem_iInter.1 hy.2 0))
    · rintro ⟨J, j⟩
      obtain ⟨i, rfl⟩ : ∃ i, J = fun _ _ => i := ⟨J 0 PUnit.unit, fin_one_eq J⟩
      obtain ⟨j, rfl⟩ : ∃ j', j = fun _ => j' := ⟨j 0, fin_one_eq j⟩
      refine fn_ext fun y hy => ?_
      have hi : F (q' y) ∈ L.U i := mem_pull.1 (Set.mem_iInter.1 hy.1 0)
      have hj : q' y ∈ L'.U j := Set.mem_iInter.1 hy.2 0
      refine (gs_res _ y _ hy _).trans ((gs_appLE pm _ _ _ _ y hy.1 _).trans ((H _ (𝟙 _) y i j hi hj).trans
        (Eq.symm ((gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·) ((gs_unit _ y _ hy _).trans (congrArg Units.val ?_))
          (gs_res _ y _ hy _))))))
      exact (gs_secMaps w i j (𝟙 _) y hi hj).trans (zpow_one _).symm
    · intro i e
      obtain ⟨i, rfl⟩ : ∃ i', i = fun _ => i' := ⟨i 0, fin_one_eq i⟩
      rfl
  · rintro ⟨t, h1, h2⟩ Z r z i j hi hj
    have hm : r z ∈ LB.wchart (L.pull F) (fun _ : Fin 1 => q') (fun _ _ => i) ⊓
        LB.wchart L' (fun _ : Fin 1 => q') (fun _ => j) :=
      ⟨Set.mem_iInter.2 fun _ => mem_pull.2 hi, Set.mem_iInter.2 fun _ => hj⟩
    have e1 := congrArg (gs r z _) (h2 (fun _ => i) (le fun _ _ => i))
    have e2 := congrArg (gs r z _) (h1 (fun _ _ => i, fun _ => j))
    refine (gs_appLE pm _ _ _ r z hm.1 _).symm.trans (e1.trans ((gs_res r z _ hm _).symm.trans (e2.trans
      ((gs_mul r z _ hm _ _).trans (congrArg₂ (· * ·) ((gs_unit r z _ hm _).trans (congrArg Units.val ?_))
        (gs_res r z _ hm _))))))
    exact (gs_secMaps w i j r z hi hj).trans (zpow_one _).symm
end GlobalTheory.LevelCoverCompare
