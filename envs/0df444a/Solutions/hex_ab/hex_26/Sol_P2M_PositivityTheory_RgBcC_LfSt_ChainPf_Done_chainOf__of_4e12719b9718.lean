-- Prove2me | solution 1 for P2M_PositivityTheory_RgBcC_LfSt_ChainPf_Done_chainOf__of_4e12719b9718
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:24:12.893658+00:00
-- url     : https://prove2.me/submissions/411e099b-f6b0-470b-9873-960432a7cc6a

import Definitions.hex_b9.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ChainOfFin
import Definitions.hex_f4.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ChainOfDone
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_47.hex_10.Thm_GlobalTheory_CompanionTheory_RCalc_isOpen_GLs
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_CompanionTheory_RCalc_mulL_apply
import Theorems.hex_5f.hex_2a.Thm_GlobalTheory_CompanionTheory_RCalc_mulR_apply
import Theorems.hex_e1.hex_93.Thm_PositivityTheory_RgBcC_LfSt_ChainOf2_dCwave_of
import Theorems.hex_6a.hex_26.Thm_PositivityTheory_RgBcC_LfSt_ChainOf2_isOpen_GLs
import Theorems.hex_1a.hex_be.Thm_PositivityTheory_RgBcC_LfSt_ChainOf2_zopDC
import Theorems.hex_cc.hex_7b.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_DCc_act_dc
import Theorems.hex_3c.hex_fc.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_DCc_dc_congr
import Theorems.hex_0e.hex_90.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_DCc_mul_mem_GLs
import Theorems.hex_81.hex_f3.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Fin_act_sum
import Theorems.hex_2b.hex_1c.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Fin_dc_sum
import Theorems.hex_d3.hex_3f.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Fin_unitary_mem_GLs
import Theorems.hex_13.hex_69.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Gam_act_equiv
import Theorems.hex_6e.hex_d3.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Ker_gamma_of_comm
import Theorems.hex_83.hex_21.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Loc_isOpen_GLs
import Theorems.hex_bf.hex_d6.Thm_PositivityTheory_RgBcC_LfSt_ChainPf_Top_dc_of_comm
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
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulL_apply
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulR_apply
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
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt PositivityTheory.RgBcC.LfSt.ChainPf PositivityTheory.RgBcC.LfSt.ChainPf.Done
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G th tw hb)
open PositivityTheory.RgBcC.LfSt.ChainPf PositivityTheory.RgBcC.LfSt.ChainPf.Eq PositivityTheory.RgBcC.LfSt.ChainPf.Loc
  PositivityTheory.RgBcC.LfSt.ChainPf.DCc PositivityTheory.RgBcC.LfSt.ChainPf.Ker PositivityTheory.RgBcC.LfSt.ChainPf.Gam PositivityTheory.RgBcC.LfSt.ChainPf.Top
  PositivityTheory.RgBcC.LfSt.ChainPf.Fin
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PositivityTheory.RgBcC.LfSt.ChainPf.Done
theorem _root_.solution (hDC : DCinCE) (hP : ParamInt) (hA : ActDer) (hI : IBPAct) (hK : KapEquiv) (hU : Unimod)
    (hR : RCalc) (hL : LgFacts) : ChainOf' := by
  intro hWE _hWS hG hKZ n lam E Fr ε ι S Γ T hC _ _ μ _ k val τ hk
  haveI := FiniteDimensional.complete ℂ E.V
  have hDW : DCwave := PositivityTheory.RgBcC.LfSt.ChainOf2.dCwave_of hDC
  have hZ : ZopDC := PositivityTheory.RgBcC.LfSt.ChainOf2.zopDC
  obtain ⟨m, c, w, g, ks, hks, hsum, -⟩ := hk
  have hks1 : ∀ i, ContDiffOn ℝ ∞ (ks i) (GLs n) := fun i => (hks i).2.1
  have hkc1 : ∀ i, Cpt (ks i) := fun i => (hks i).2.2.1
  have hke1 : ∀ i, ∀ y ∈ GLs n, ∀ k₂ : Matrix.unitaryGroup (Fin n) ℂ, ks i (y * k₂.1) = ks i y * E.ρ k₂ := by
    intro i y hy k₂
    have := (hks i).2.2.2.1 y hy 1 k₂
    simpa using this

  have hsm : ContDiffOn ℝ ∞ k (GLs n) :=
    (ContDiffOn.sum fun i _ => (hks1 i).const_smul (c i)).congr fun y hy => hsum y hy
  have hcp : Cpt k := by
    choose R hR using hkc1
    refine ⟨∑ i, max (R i) 0, fun y hy hlt => ?_⟩
    rw [hsum y hy]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hle : R i ≤ ∑ j, max (R j) 0 :=
      (le_max_left _ _).trans (Finset.single_le_sum (f := fun j => max (R j) 0) (fun j _ => le_max_right _ _)
        (Finset.mem_univ i))
    rw [hR i y hy (lt_of_le_of_lt hle hlt), smul_zero]
  have hke : ∀ y ∈ GLs n, ∀ k₂ : Matrix.unitaryGroup (Fin n) ℂ, k (y * k₂.1) = k y * E.ρ k₂ := by
    intro y hy k₂
    rw [hsum _ (mul_mem_GLs hy (unitary_mem_GLs k₂)), hsum y hy, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hke1 i y hy k₂, smul_mul_assoc]
  have hcont : ∀ i, ContinuousOn (ks i) (GLs n) := fun i => (hks1 i).continuousOn
  have h1 : (1 : Mat n) ∈ GLs n := by simp [GLs]

  let ΓE : E.V ≃L[ℂ] E.V := ContinuousLinearEquiv.equivOfInverse Γ Γ
    (fun v => by rw [← ContinuousLinearMap.mul_apply, hC.Γsq]; rfl)
    (fun v => by rw [← ContinuousLinearMap.mul_apply, hC.Γsq]; rfl)
  have hΓρ : ∀ k₀ : Matrix.unitaryGroup (Fin n) ℂ, Γ * E.ρ k₀ = E.ρ k₀ * Γ := by
    intro k₀
    have := hC.ΓFr k₀.1 (unitary_mem_GLs k₀)
    rwa [hC.onK] at this
  have hA' : ∀ (k₀ : Matrix.unitaryGroup (Fin n) ℂ) v, ΓE (E.ρ k₀ v) = E.ρ k₀ (ΓE v) := by
    intro k₀ v
    show Γ (E.ρ k₀ v) = E.ρ k₀ (Γ v)
    rw [← ContinuousLinearMap.mul_apply, hΓρ]
    rfl
  have hΓc : ∀ f ∈ CE E, act μ E k (fun x => Γ (f x)) 1 = Γ (act μ E k f 1) := by
    intro f hf
    have hfΓ : ContinuousOn (fun x => Γ (f x)) (GLs n) := continuousOn_const.clm_apply hf.1.continuousOn
    rw [act_sum hL μ E c ks k hsum hcont hkc1 _ hfΓ 1 h1, act_sum hL μ E c ks k hsum hcont hkc1 _ hf.1.continuousOn 1 h1,
      map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    congr 1
    exact act_equiv hWE μ E ΓE hA' (w i) (g i) (ks i) (hks i).2 f hf

  have hDc : ∀ f ∈ CE E, act μ E k (DC ε Fr f) 1 = DC ε Fr (act μ E k f) 1 := by
    intro f hf
    have hDf := hDC n lam E Fr ε ι S Γ T hC f hf
    have hsmooth : ∀ i, ContDiffOn ℝ ∞ (act μ E (ks i) f) (GLs n) := fun i =>
      (hA hU n μ E (ks i) f (hks1 i) (hkc1 i) hf.1).1
    have eqk : Set.EqOn (act μ E k f) (fun x => ∑ i, c i • act μ E (ks i) f x) (GLs n) := fun x hx =>
      act_sum hL μ E c ks k hsum hcont hkc1 f hf.1.continuousOn x hx
    rw [act_sum hL μ E c ks k hsum hcont hkc1 _ hDf.1.continuousOn 1 h1, dc_congr ε Fr (isOpen_GLs n) eqk h1,
      dc_sum ε Fr c _ fun i => ((hsmooth i).differentiableOn (by simp)).differentiableAt ((isOpen_GLs n).mem_nhds h1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [act_dc hDW hP hZ hG hWE hC μ (w i) (g i) τ (hks i).1 (ks i) (hks i).2 f hf]
  intro y hy
  refine ⟨gamma_of_comm hKZ hL Γ hΓρ μ k hsm.continuousOn hke hΓc y hy, ?_⟩
  exact dc_of_comm hA hI hK hKZ hU hR hL hC μ k hsm hcp hke hDc y hy
end PositivityTheory.RgBcC.LfSt.ChainPf.Done
