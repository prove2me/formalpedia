-- Prove2me | solution 1 for GlobalTheory.SUVol.image_suExp_mem_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:58:33.092208+00:00
-- url     : https://prove2.me/submissions/3b4e6711-6edb-4be6-af77-55ace74c5390

import Mathlib
import Definitions.hex_da.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompactDualHaar_372789bc53a272b8
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMatExp
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
import Theorems.hex_38.hex_ea.Thm_GlobalTheory_SUVol_continuous_twist
import Theorems.hex_bd.hex_73.Thm_GlobalTheory_SUVol_exp_twist_eq
import Theorems.hex_85.hex_68.Thm_GlobalTheory_SUVol_suMat_injective
import Theorems.hex_cb.hex_fc.Thm_GlobalTheory_SUVol_continuous_suMat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_db.hex_db.Thm_GlobalTheory_UpqExpChart_exists_chart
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
noncomputable section
open GlobalTheory GlobalTheory.SUVol
open MeasureTheory Filter Topology Matrix Metric Set
open scoped ENNReal NNReal
variable {ι : Type} {r : ℕ} {H : ι → Matrix (Fin r) (Fin r) ℂ}
namespace GlobalTheory.SUVol
theorem _root_.solution [Fintype ι] (hH : ∀ i, (H i).det ≠ 0) {U : Set (suLie H)} (hU : U ∈ 𝓝 0) :
    suExp hH '' U ∈ 𝓝 (1 : suGrp H) := by
  obtain ⟨e, he, h0⟩ := GlobalTheory.UpqExpChart.exists_chart (n := Fin r)
  have hinj : Set.InjOn NormedSpace.exp e.source := he ▸ e.injOn
  have he0 : e 0 = 1 := by rw [he]; exact NormedSpace.exp_zero
  have h1 : (1 : Matrix (Fin r) (Fin r) ℂ) ∈ e.target := he0 ▸ e.map_source h0
  have hs1 : e.symm 1 = 0 := he0 ▸ e.left_inv h0
  have hm : ∀ i, Tendsto (fun g : suGrp H => suMat g i) (𝓝 1) (𝓝 1) := fun i =>
    ((continuous_apply i).comp continuous_suMat).tendsto 1
  have hZ : ∀ i, Tendsto (fun g : suGrp H => e.symm (suMat g i)) (𝓝 1) (𝓝 0) := fun i =>
    hs1 ▸ (e.continuousAt_symm h1).tendsto.comp (hm i)
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).1 hU
  have a1 : ∀ᶠ g : suGrp H in 𝓝 1, ∀ i, suMat g i ∈ e.target :=
    eventually_all.2 fun i => hm i (e.open_target.mem_nhds h1)
  have a2 : ∀ᶠ g : suGrp H in 𝓝 1, ∀ i, twist (H i) (e.symm (suMat g i)) ∈ e.source :=
    eventually_all.2 fun i => (((continuous_twist (H i)).tendsto 0).comp (hZ i))
      (e.open_source.mem_nhds (by simpa [twist] using h0))
  have a3 : ∀ᶠ g : suGrp H in 𝓝 1, ∀ i, (e.symm (suMat g i)).trace ∈ ball (0 : ℂ) 1 :=
    eventually_all.2 fun i => ((continuous_id.matrix_trace.tendsto 0).comp (hZ i))
      (isOpen_ball.mem_nhds (by simp))
  have a4 : ∀ᶠ g : suGrp H in 𝓝 1, (fun i => e.symm (suMat g i)) ∈ V :=
    (tendsto_pi_nhds.2 hZ) hV
  filter_upwards [a1, a2, a3, a4] with g b1 b2 b3 b4
  have hexp : ∀ i, NormedSpace.exp (e.symm (suMat g i)) = suMat g i := fun i => he ▸ e.right_inv (b1 i)
  have hmem : (fun i => e.symm (suMat g i)) ∈ suLie H := by
    intro i
    refine ⟨(twist_eq_iff (hH i) _).1 (hinj (b2 i) (e.map_target (b1 i)) (exp_twist_eq (hH i) ?_)), ?_⟩
    · rw [hexp]; exact (g.2 i).1
    · have c1 : Complex.exp (e.symm (suMat g i)).trace = Complex.exp 0 := by
        rw [← det_exp, hexp, Complex.exp_zero]; exact (g.2 i).2
      have c2 := (abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt (mem_ball_zero_iff.1 (b3 i))))
      have := Real.pi_gt_three
      exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [c2.1]) (by linarith [c2.2])
        (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]) c1
  exact ⟨⟨_, hmem⟩, hVU b4, suMat_injective (funext hexp)⟩
end GlobalTheory.SUVol
