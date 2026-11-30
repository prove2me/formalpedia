-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.VtMove.twist_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:41:18.255305+00:00
-- url     : https://prove2.me/submissions/68cec2d1-a56a-40c1-b57d-2aa4812f475d

import Definitions.hex_0f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_RegTie
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_e6.hex_cc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_MixEnd
import Definitions.hex_fd.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_VtMove
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.VtMove
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over S'} {T₀ : Over S} (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.VtMove
theorem _root_.solution {S₁ : Scheme.{0}} {A₁ : Over S₁} [GrpObj A₁] {M : LB A₁.left} (hM : M.IsLB) {T : Over S₁}
    {ψ : T ⊗ A₁ ⟶ T ⊗ A₁} {m : T ⊗ A₁ ⟶ A₁} {hm : ψ ≫ snd T A₁ = m} {a b : ℤ}
    {α : LB.Gen (LB.LinComb M (K := Fin 2) ![(snd T A₁).left, m.left] ![a, -b])} (hα : α.IsGen)
    {s : LB.Sec (LPow A₁ M b T)} {s' : LB.Sec (LPow A₁ M a T)}
    (h : ∀ (y : (T ⊗ A₁).left) (J : ((T ⊗ A₁).left ⟶ A₁.left) → M.ι), Good M y J →
      sval s' (𝟙 _) y J = (val α (𝟙 _) y J).val * sval s ψ.left y J) :
    IsTwistPull A₁ M ψ m hm a b α s s' := by
  intro j
  refine fn_ext fun y hy => ?_
  choose I hI using fun χ : (T ⊗ A₁).left ⟶ A₁.left => exists_chart hM (χ y)
  have hG : Good M y I := hI
  dsimp only
  have hz0 : (𝟙 (T ⊗ A₁).left : (T ⊗ A₁).left ⟶ _) y ∈
      LB.wchart M (fun _ : Fin 1 => (snd T A₁).left) (fun _ => j 0) := chart_le_zero A₁ M m j hy
  have hz1 : ψ.left y ∈ LB.wchart M (fun _ : Fin 1 => (snd T A₁).left) (fun _ => j 1) := chart_le_pull A₁ M ψ m hm j hy
  have hψm : ψ.left ≫ (snd T A₁).left = 𝟙 _ ≫ m.left := by rw [Category.id_comp, ← Over.comp_left, hm]
  have eL := (gs_res (𝟙 _) y (chart_le_zero A₁ M m j) hy (s'.f fun _ => j 0)).trans
    (sec_trans s' (𝟙 _) y hz0 (hG.mem (fun _ : Fin 1 => (snd T A₁).left) (𝟙 _)))
  have eA := (gs_unit (𝟙 _) y _ hy (α.s j)).trans
    (congrArg Units.val (gen_trans hα (𝟙 _) y hy (hG.mem ![(snd T A₁).left, m.left] (𝟙 _))))
  have eS := (gs_res (𝟙 _) y (chart_le_pull A₁ M ψ m hm j) hy ((ψ.left.app _).hom (s.f fun _ => j 1))).trans
    ((gs_pull (𝟙 _) ψ.left y _ hz1 (s.f fun _ => j 1)).trans ((congrArg (fun q => gs q y _ (s.f fun _ => j 1))
      (Category.id_comp ψ.left)).trans (sec_trans s ψ.left y hz1 (hG.mem (fun _ : Fin 1 => (snd T A₁).left) ψ.left))))
  have key : trF (L := M) (fun _ : Fin 1 => (snd T A₁).left) (fun _ => a) (𝟙 _) y (fun _ => j 0)
        (fun _ => I (𝟙 _ ≫ (snd T A₁).left)) =
      trF (L := M) ![(snd T A₁).left, m.left] ![a, -b] (𝟙 _) y j
          (fun k => I (𝟙 _ ≫ (![(snd T A₁).left, m.left] : Fin 2 → _) k)) *
        trF (L := M) (fun _ : Fin 1 => (snd T A₁).left) (fun _ => b) ψ.left y (fun _ => j 1)
          (fun _ => I (ψ.left ≫ (snd T A₁).left)) := by
    simp only [trF, Fin.prod_univ_one, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hψm]
    simp only [zpow_neg, _root_.mul_assoc]
    exact (_root_.mul_one _).symm.trans (congrArg (HMul.hMul _) (inv_mul_cancel _).symm)
  refine eL.trans (Eq.trans ?_ (gs_mul (𝟙 _) y _ hy _ _).symm)
  rw [eA, eS]
  have hv : gs (𝟙 _) y (LB.wchart M (fun _ : Fin 1 => (snd T A₁).left) fun _ => I (𝟙 _ ≫ (snd T A₁).left))
        (s'.f fun _ => I (𝟙 _ ≫ (snd T A₁).left)) =
      (gm (𝟙 _) y (LB.wchart M ![(snd T A₁).left, m.left] fun k => I (𝟙 _ ≫ (![(snd T A₁).left, m.left] : Fin 2 → _) k))
        (α.s fun k => I (𝟙 _ ≫ (![(snd T A₁).left, m.left] : Fin 2 → _) k))).val *
      gs ψ.left y (LB.wchart M (fun _ : Fin 1 => (snd T A₁).left) fun _ => I (ψ.left ≫ (snd T A₁).left))
        (s.f fun _ => I (ψ.left ≫ (snd T A₁).left)) := h y I hG
  have kv := congrArg Units.val key
  simp only [Units.val_mul] at kv ⊢
  exact (congrArg (HMul.hMul _) hv).trans ((congrArg (fun q => q * _) kv).trans (by ring))
end ReciprocityTheory.ChartRestriction.G.PullbackSections.VtMove
