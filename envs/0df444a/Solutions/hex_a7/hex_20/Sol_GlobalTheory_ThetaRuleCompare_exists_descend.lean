-- Prove2me | solution 1 for GlobalTheory.ThetaRuleCompare.exists_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:21:58.590811+00:00
-- url     : https://prove2.me/submissions/450513d2-a87f-4e7b-97a5-51aeeea25b31

import Mathlib
import Definitions.hex_d7.hex_0f.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsThRule
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_f5.hex_32.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ColumnSectionIdeal
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_a2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkMapInjectiveOfFlat
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_f0.hex_18.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsVtOverIsUUOverBaseChange
import Definitions.hex_81.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslationSectionsUniversalObject
import Definitions.hex_e0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFaithfullyFlatCoverLevelSections
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValueBaseChange
import Definitions.hex_89.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThValAtAndNotIsThValue
import Theorems.hex_2b.hex_79.Thm_GlobalTheory_ThetaRuleCompare_isPullback_whisker
import Theorems.hex_8a.hex_52.Thm_GlobalTheory_ThetaRuleCompare_sec_ext
import Theorems.hex_21.hex_1e.Thm_GlobalTheory_ThetaRuleCompare_chart_ge
import Theorems.hex_aa.hex_d2.Thm_GlobalTheory_ThetaRuleCompare_gs_pullS
import Theorems.hex_b5.hex_4b.Thm_GlobalTheory_AbLaw_SecBC_isPullback_whisker
import Theorems.hex_29.hex_92.Thm_GlobalTheory_AbLaw_SecBC_sec_ext
import Theorems.hex_2d.hex_ce.Thm_GlobalTheory_AbLaw_Seesaw_sec_ext
import Theorems.hex_fd.hex_d7.Thm_GlobalTheory_AmpleLocal_sec_ext
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_6c.hex_c7.Thm_GlobalTheory_FunDescent_app_injective
import Theorems.hex_92.hex_bb.Thm_GlobalTheory_FunDescent_exists_app_eq
import Theorems.hex_51.hex_e9.Thm_GlobalTheory_SecAff_chart_ge
import Theorems.hex_a8.hex_cb.Thm_GlobalTheory_SecAff_isPullback_whisker
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_07.hex_34.Thm_GlobalTheory_TwistBaseChange_eq_pullS_of_isPullSec
import Theorems.hex_14.hex_f4.Thm_GlobalTheory_VVRank_isPullSec_pullS
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.VVRank (pullS isPullSec_pullS)
open GlobalTheory.TwistBaseChange (eq_pullS_of_isPullSec)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaRuleCompare
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {a : ℤ}
namespace GlobalTheory.ThetaRuleCompare
theorem _root_.solution {T T' : Over S} (π : T' ⟶ T) [Flat π.left] [Surjective π.left] [QuasiCompact π.left]
    (F' : LB.Sec (LPow A L a T'))
    (H : ∀ (T'' : Over S) (g₁ g₂ : T'' ⟶ T'), g₁ ≫ π = g₂ ≫ π → pullS A a g₁ F' = pullS A a g₂ F') :
    ∃ F : LB.Sec (LPow A L a T), pullS A a π F = F' := by
  have P := (isPullback_whisker (A := A) π).flip
  have : Flat (π ▷ A).left := MorphismProperty.of_isPullback P ‹_›
  have : Surjective (π ▷ A).left := MorphismProperty.of_isPullback P ‹_›
  have : QuasiCompact (π ▷ A).left := MorphismProperty.of_isPullback P ‹_›
  have appLE : ∀ {Z Y : Scheme.{0}} (g : Z ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ g ⁻¹ᵁ U) (b : Γ(Y, U)) (z : Z),
      gs (𝟙 Z) z ⊤ ((g.appLE U ⊤ h).hom b) = gs g z U b := fun {Z Y} g U h b z =>
    (gs_res (𝟙 Z) z h trivial ((g.app U).hom b)).trans
      ((gs_pull (𝟙 Z) g z U (h (x := z) trivial) b).trans (by rw [Category.id_comp]))
  have desc : ∀ j : Fin 1 → L.ι, ∃ b : Γ((T ⊗ A).left, (LPow A L a T).U j), ((π ▷ A).left.app _).hom b =
      ((T' ⊗ A).left.presheaf.map (homOfLE (chart_ge π j)).op).hom (F'.f j) := fun j => by
    refine FunDescent.exists_app_eq _ _ _ fun Z g₁ g₂ h₁ h₂ e => fn_ext fun z _ => ?_
    rw [appLE, appLE, gs_res _ z _ (h₁ (x := z) trivial), gs_res _ z _ (h₂ (x := z) trivial)]
    have w : g₂ ≫ (T' ⊗ A).hom = g₁ ≫ (T' ⊗ A).hom := by
      rw [← Over.w (π ▷ A), ← Category.assoc, ← e, Category.assoc]
    let G₁ : Over.mk (g₁ ≫ (T' ⊗ A).hom) ⟶ T' ⊗ A := Over.homMk g₁ rfl
    let G₂ : Over.mk (g₁ ≫ (T' ⊗ A).hom) ⟶ T' ⊗ A := Over.homMk g₂ w
    have E : G₁ ≫ π ▷ A = G₂ ≫ π ▷ A := Over.OverMorphism.ext e
    have E₁ : (G₁ ≫ fst _ _) ≫ π = (G₂ ≫ fst _ _) ≫ π := by
      rw [Category.assoc, Category.assoc, ← whiskerRight_fst, ← Category.assoc, E, Category.assoc]
    have E₂ : G₂ ≫ snd _ _ = G₁ ≫ snd _ _ := by
      rw [← whiskerRight_snd π, ← Category.assoc, ← E, Category.assoc]
    have k : ∀ G : Over.mk (g₁ ≫ (T' ⊗ A).hom) ⟶ T' ⊗ A, G ≫ snd _ _ = G₁ ≫ snd _ _ →
        G.left z ∈ (LPow A L a T').U j → gs G.left z _ (F'.f j) =
          gs (lift (𝟙 _) (G₁ ≫ snd _ _)).left z _ ((pullS A a (G ≫ fst _ _) F').f j) := fun G hG hz => by
      have e' : (lift (𝟙 _) (G₁ ≫ snd _ _)).left ≫ ((G ≫ fst _ _) ▷ A).left = G.left := by
        rw [← Over.comp_left, lift_whiskerRight, Category.id_comp, ← hG, ← comp_lift, lift_fst_snd,
          Category.comp_id]
      refine Eq.trans ?_ (gs_pullS _ _ _ z j (chart_ge (G ≫ fst _ _) j ?_)).symm
      · rw [e']
      · exact (congrArg (fun q => q z ∈ (LPow A L a T').U j) e').mpr hz
    exact (k G₁ rfl (chart_ge π j (h₁ (x := z) trivial))).trans
      ((congrArg (fun u => gs _ z _ (LB.Sec.f u j)) (H _ _ _ E₁)).trans
        (k G₂ E₂ (chart_ge π j (h₂ (x := z) trivial))).symm)
  choose b hb using desc
  have hv : ∀ j (w : (T' ⊗ A).left), (π ▷ A).left w ∈ (LPow A L a T).U j →
      gs (𝟙 _ ≫ (π ▷ A).left) w _ (b j) = gs (𝟙 _) w _ (F'.f j) := fun j w hw =>
    (gs_pull (𝟙 _) _ w _ hw _).symm.trans ((congrArg (gs (𝟙 _) w _) (hb j)).trans
      (gs_res (𝟙 _) w (chart_ge π j) hw _))
  refine ⟨⟨b, fun j j' => FunDescent.app_injective (π ▷ A).left _ (fn_ext fun w hw => ?_)⟩,
    sec_ext fun j => fn_ext fun w hw => ?_⟩
  · have hw' : (𝟙 _ ≫ (π ▷ A).left) w ∈ (LPow A L a T).U j ⊓ (LPow A L a T).U j' := hw
    refine (gs_pull (𝟙 _) _ w _ hw' _).trans (Eq.trans ?_ (gs_pull (𝟙 _) _ w _ hw' _).symm)
    refine ((gs_res _ w _ hw' _).trans ((hv j w hw'.1).trans
      (sec_trans (L := L) (φ := fun _ : Fin 1 => (snd T' A).left) (ε := fun _ => a) F' (𝟙 _) w
        (chart_ge (a := a) π j hw'.1) (chart_ge (a := a) π j' hw'.2)))).trans (Eq.symm ?_)
    refine (gs_mul _ w _ hw' _ _).trans (congrArg₂ (· * ·) ((gs_unit _ w _ hw' _).trans (congrArg Units.val
      ((gm_linComb L _ _ _ w j j' hw'.1 hw'.2).trans ?_))) ((gs_res _ w _ hw' _).trans (hv j' w hw'.2)))
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Category.assoc, VVRank.whisker_snd_left]
  · exact (gs_pullS π _ _ w j hw).trans (hv j w (chart_le_res A L (π ▷ A) (whiskerRight_snd _ _) a j hw))
end GlobalTheory.ThetaRuleCompare
