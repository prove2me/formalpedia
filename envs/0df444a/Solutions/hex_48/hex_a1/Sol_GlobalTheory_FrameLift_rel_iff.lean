-- Prove2me | solution 1 for GlobalTheory.FrameLift.rel_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:40:28.977149+00:00
-- url     : https://prove2.me/submissions/29b2ad13-f2ce-4016-8e7a-38834e996bdc

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Theorems.hex_1c.hex_d4.Thm_GlobalTheory_FrameLift_mem_ch
import Theorems.hex_f5.hex_43.Thm_GlobalTheory_FrameLift_exists_const
import Theorems.hex_8e.hex_75.Thm_GlobalTheory_FrameLift_sv_trans
import Theorems.hex_ae.hex_84.Thm_GlobalTheory_FrameLift_pt_eq
import Theorems.hex_a0.hex_65.Thm_GlobalTheory_FrameLift_gm_linCombIso_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.FrameLift
open TopologicalSpace
variable {A A₂ Y Y' Y₂ B : Scheme.{0}}
variable {L : LB A} {L₂ : LB A₂} {φ : A₂ ⟶ A}
namespace GlobalTheory.FrameLift
theorem _root_.solution (w : LB.Iso L₂ (L.pull φ)) {q₂ : Y₂ ⟶ A₂} {q : Y ⟶ A} {p : Y₂ ⟶ Y} (hp : p ≫ q = q₂ ≫ φ)
    (s₂ : LB.Sec (LOne L₂ q₂)) (s : LB.Sec (LOne L q)) :
    (∃ t : LB.Sec (LOne (L.pull φ) q₂), SecMaps (LB.linCombIso w (K := Fin 1) (fun _ => q₂) (fun _ => 1)) s₂ t ∧
      ∀ (i : Fin 1 → L.ι) (h : (LOne (L.pull φ) q₂).U (fun _ _ => i 0) ≤ p ⁻¹ᵁ (LOne L q).U i),
        (p.appLE _ _ h).hom (s.f i) = t.f (fun _ _ => i 0)) ↔ Rel w p s₂ s := by
  have le : ∀ J : Fin 1 → PUnit → L.ι, (LOne (L.pull φ) q₂).U J ≤ p ⁻¹ᵁ ch L q (J 0 PUnit.unit) := fun J y hy =>
    mem_ch.2 ((congrArg (· ∈ L.U _) (pt_eq hp y)).mpr ((mem_pull (x := q₂ y)).1 (Set.mem_iInter.1 hy 0)))
  have v : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y₂) (z : Z) i j,
      r z ∈ ch (L.pull φ) q₂ (fun _ => i) ⊓ ch L₂ q₂ j →
      gm r z (ch (L.pull φ) q₂ (fun _ => i) ⊓ ch L₂ q₂ j)
        ((LB.linCombIso w (K := Fin 1) (fun _ => q₂) (fun _ => 1)).s (fun _ _ => i, fun _ => j)) =
        gw w (r ≫ q₂) z i j := fun Z r z i j hz => by
    exact (gm_linCombIso_pull w (fun _ : Fin 1 => q₂) (fun _ => 1) r z (fun _ => i) (fun _ => j) hz).trans
      (by rw [Fintype.prod_unique, zpow_one])
  constructor
  · rintro ⟨t, h₁, h₂⟩ Z r z i j hi hj
    have hz : r z ∈ ch (L.pull φ) q₂ (fun _ => i) ⊓ ch L₂ q₂ j := ⟨mem_ch.2 (mem_pull.2 hi), mem_ch.2 hj⟩
    have a := congrArg (gs r z _) (h₂ (fun _ => i) (le fun _ _ => i))
    have b := congrArg (gs r z (ch (L.pull φ) q₂ (fun _ => i) ⊓ ch L₂ q₂ j)) (h₁ (fun _ _ => i, fun _ => j))
    exact (gs_appLE p _ _ _ r z hz.1 _).symm.trans (a.trans ((gs_res r z _ hz _).symm.trans (b.trans
      ((gs_mul r z _ hz _ _).trans (congrArg₂ (· * ·) ((gs_unit r z _ hz _).trans (congrArg Units.val (v Z r z i j hz)))
        (gs_res r z _ hz _))))))
  · intro H
    refine ⟨⟨fun J => (p.appLE _ _ (le J)).hom (s.f fun _ => J 0 PUnit.unit), fun J J' => fn_ext fun y hy => ?_⟩,
      ?_, fun i h => ?_⟩
    · refine ((gs_res _ y _ hy _).trans (gs_appLE p _ _ _ _ y hy.1 _)).trans
        ((sv_trans s (𝟙 Y₂ ≫ p) y (mem_ch.1 (le J hy.1)) (mem_ch.1 (le J' hy.2))).trans
        (Eq.symm ((gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·)
        ((gs_unit _ y _ hy _).trans (congrArg Units.val ((gm_linComb _ _ _ (𝟙 Y₂) y J J' hy.1 hy.2).trans ?_)))
        ((gs_res _ y _ hy _).trans (gs_appLE p _ _ _ _ y hy.2 _))))))
      rw [Fintype.prod_unique, zpow_one]
      refine (gm_pull_g L φ (𝟙 Y₂ ≫ q₂) y _ _ (Set.mem_iInter.1 hy.1 0) (Set.mem_iInter.1 hy.2 0)).trans ?_
      rw [Category.assoc, Category.assoc, hp]
    · rintro ⟨J, j⟩
      obtain ⟨J, rfl⟩ := exists_const J
      obtain ⟨j, rfl⟩ := exists_const j
      obtain ⟨i, rfl⟩ : ∃ i, J = fun _ => i := ⟨J PUnit.unit, rfl⟩
      refine fn_ext (V := ch (L.pull φ) q₂ (fun _ => i) ⊓ ch L₂ q₂ j) fun y hy => ?_
      have a := H _ (𝟙 Y₂) y i j ((mem_pull (x := q₂ y)).1 (mem_ch.1 hy.1)) (mem_ch.1 hy.2)
      refine ((gs_res (𝟙 Y₂) y _ hy _).trans (gs_appLE p _ _ _ (𝟙 Y₂) y hy.1 _)).trans (a.trans (Eq.symm ?_))
      exact (gs_mul (𝟙 Y₂) y _ hy _ _).trans (congrArg₂ (· * ·) ((gs_unit (𝟙 Y₂) y _ hy _).trans
        (congrArg Units.val (v _ (𝟙 Y₂) y i j hy))) (gs_res (𝟙 Y₂) y _ hy _))
    · obtain ⟨i, rfl⟩ := exists_const i
      rfl
end GlobalTheory.FrameLift
