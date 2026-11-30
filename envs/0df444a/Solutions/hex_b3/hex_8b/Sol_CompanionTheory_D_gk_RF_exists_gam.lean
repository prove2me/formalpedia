-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.exists_gam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:56:57.790204+00:00
-- url     : https://prove2.me/submissions/1b3a3eca-b414-48b1-ba2d-da6a60013a08

import Definitions.hex_e4.hex_59.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_NilpotentSubgroupRepresentation
import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_b1.hex_ad.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_SecondOrderExpAtInfinitePlace
import Theorems.hex_27.hex_b8.Thm_CompanionTheory_D_gk_RF_xw_nat
import Theorems.hex_47.hex_e2.Thm_CompanionTheory_D_gk_RF_smul_xw
import Theorems.hex_d3.hex_e9.Thm_CompanionTheory_D_gk_RF_atM_neg
import Theorems.hex_b9.hex_96.Thm_CompanionTheory_D_gk_RF_atM_sum
import Theorems.hex_27.hex_be.Thm_CompanionTheory_D_gk_RF_second_order_exp_at_infinite_place
import Theorems.hex_0f.hex_af.Thm_CompanionTheory_D_gk_RF_atV_smulC
import Theorems.hex_93.hex_78.Thm_CompanionTheory_D_gk_RF_int_xw
import Theorems.hex_08.hex_64.Thm_CompanionTheory_D_gk_RF_second_order_exp_congruence
import Theorems.hex_11.hex_45.Thm_CompanionTheory_D_gk_RF_Lowers_neg
import Theorems.hex_60.hex_00.Thm_CompanionTheory_D_gk_RF_nilpotent_lie_algebra
import Theorems.hex_3f.hex_7e.Thm_CompanionTheory_D_gk_RF_nilpotent_subgroup_representation
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Matrix MeasureTheory NumberField Topology
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows
variable (I : AutInst)
namespace CompanionTheory.D.gk.RF
theorem _root_.solution (hT : Transp) (M c : ℕ) (hc : ∀ i j, IsIntegral ℤ (((c : I.E) • I.J) i j)) {d : ℕ}
    {w β : Fin d → Fin I.n → I.E} (hw : ∀ i, w i ∈ IntV I) (hβ : ∀ i, β i ∈ IntV I)
    (hW : Isot I.J (Submodule.span I.E (Set.range w))) (hβW : ∀ i, β i ∈ perp I.J (Submodule.span I.E (Set.range w))) :
    ∃ γ ∈ GamSet I M, ∀ v, uMat (γ v) =
      ex2 (-∑ i, xw (Formalism.REAL.Jm (I.ε v)) (atV I v (w i)) (((2 * M * c : ℕ) : ℂ) • atV I v (β i))) := by
  obtain ⟨hJ, -, -, -, -, -, hxw, hU⟩ := hT I
  have hd : IsUnit I.J.det := isUnit_iff_ne_zero.2 I.J_det
  obtain ⟨a1, -, -, -⟩ := nilpotent_lie_algebra I.E I.n I.J _ hJ hd hW
  let X := ∑ i, xw I.J (w i) (((2 * M * c : ℕ) : I.E) • β i)
  have hX : InL I.J _ X := (nilpotent_subgroup_representation I.E I.n I.J _ hJ hd hW d w rfl).1 _ fun i => Submodule.smul_mem _ _ (hβW i)
  let Y := ∑ i, xw ((c : I.E) • I.J) (w i) (β i)
  have hY : ∀ i j, IsIntegral ℤ (Y i j) := fun i j => by
    simp only [Y, Matrix.sum_apply]
    exact IsIntegral.sum _ fun k _ => int_xw I hc (hw k) (hβ k) i j
  have hXY : X = ((2 * M : ℕ) : I.E) • Y := by
    simp only [X, Y, xw_nat]
    simp only [Finset.smul_sum, ← smul_xw, smul_smul, Nat.cast_mul]
  obtain ⟨-, -, i1, hN⟩ := a1 X hX
  obtain ⟨u2, -, i2, -⟩ := a1 _ hN
  rw [neg_neg] at i2
  let γ : GL (Fin I.n) I.E := ⟨ex2 (-X), ex2 X, i2, i1⟩
  have hγ : γ ∈ Formalism.UG.UJ (starRingEnd I.E) I.J := u2
  obtain ⟨g, hg⟩ := hU γ hγ
  refine ⟨g, ⟨γ, ⟨hγ, ?_, ?_⟩, hg⟩, fun v => ?_⟩
  · show Cong I M (ex2 (-X))
    rw [hXY, ← smul_neg]
    exact second_order_exp_congruence I M fun i j => (hY i j).neg
  · show Cong I M (ex2 X)
    rw [hXY]
    exact second_order_exp_congruence I M hY
  · rw [hg]
    show atM I v (ex2 (-X)) = _
    simp only [second_order_exp_at_infinite_place, atM_neg, X, atM_sum, hxw, atV_smulC, map_natCast]
end CompanionTheory.D.gk.RF
