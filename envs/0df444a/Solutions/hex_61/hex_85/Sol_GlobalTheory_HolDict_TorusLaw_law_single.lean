-- Prove2me | solution 1 for GlobalTheory.HolDict.TorusLaw.law_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T19:06:15.10516+00:00
-- url     : https://prove2.me/submissions/77f605b9-577d-40b2-b18b-ba396b6ed7c0

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_6d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLawOfKilled
import Theorems.hex_7f.hex_f3.Thm_GlobalTheory_HolDict_TorusLaw_cd_smul
import Theorems.hex_e6.hex_f1.Thm_GlobalTheory_HolDict_TorusLaw_cd_neg
import Theorems.hex_70.hex_95.Thm_GlobalTheory_HolDict_TorusLaw_cd_adj
import Theorems.hex_05.hex_c5.Thm_GlobalTheory_HolDict_TorusLaw_conjH_cd
import Theorems.hex_66.hex_d1.Thm_GlobalTheory_HolDict_TorusLaw_torEl_add
import Theorems.hex_5e.hex_8e.Thm_GlobalTheory_HolDict_TorusLaw_torEl_zero
import Theorems.hex_1a.hex_35.Thm_GlobalTheory_HolDict_TorusLaw_mul_torEl_mem
import Theorems.hex_ba.hex_dd.Thm_GlobalTheory_HolDict_TorusLaw_torCh_single
import Theorems.hex_6c.hex_fe.Thm_GlobalTheory_HolDict_TorusLaw_oneP_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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


section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HolDict.TorusLaw
variable {n : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Hm : ι → Mt n} {q : ι → ℕ} {x₀ : ι → Mt n} {w : ι → Fin n → ℤ}
private lemma der_zero' (τ : ι) (f : (ι → Mt n) → ℂ) (u : ι → Mt n) : der τ (0 : Mt n) f u = 0 := by
  unfold der
  simp [NormedSpace.exp_zero]
end GlobalTheory.HolDict.TorusLaw
namespace GlobalTheory.HolDict
end GlobalTheory.HolDict
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.TorusLaw
variable {n : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Hm : ι → Mt n} {q : ι → ℕ} {x₀ : ι → Mt n} {w : ι → Fin n → ℤ}
namespace GlobalTheory.HolDict.TorusLaw
theorem _root_.solution (h : ∀ τ, OrthFr (Hm τ) (q τ) (x₀ τ)) {f : (ι → Mt n) → ℂ} (hs : SmFn Hm f) (hk : KilledFn Hm x₀ w f)
    (τ : ι) (a : Fin n) (t : ℝ) {u : ι → Mt n} (hu : u ∈ UG Hm) :
    f (u * torEl x₀ (Pi.single τ (Pi.single a t))) = torCh w (Pi.single τ (Pi.single a t)) * f u := by
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ → ι → Mt n, S = fun r => torEl x₀ (Pi.single τ (Pi.single a r)) := ⟨_, rfl⟩
  have hS_add : ∀ r r', S (r + r') = S r * S r' := by
    intro r r'
    rw [hSdef]
    simp only [Pi.single_add]
    exact torEl_add h _ _
  have hS0 : S 0 = 1 := by
    rw [hSdef]
    simp only [Pi.single_zero]
    exact torEl_zero h
  have hS_mem : ∀ v ∈ UG Hm, ∀ r, v * S r ∈ UG Hm := by
    intro v hv r
    rw [hSdef]
    exact mul_torEl_mem h _ hv
  obtain ⟨Y, hY⟩ : ∃ Y : Mt n, Y = cd (x₀ τ) (Pi.single a (-Complex.I)) := ⟨_, rfl⟩
  have hexp : ∀ r : ℝ, (Pi.mulSingle τ (NormedSpace.exp (r • Y)) : ι → Mt n) = S (-r) := by
    intro r
    rw [hSdef, hY]
    exact oneP_eq h τ a r
  have hYlie : Y ∈ lieH (Hm τ) := by
    show Yᴴ * Hm τ + Hm τ * Y = 0
    have hst : star (Pi.single a (-Complex.I) : Fin n → ℂ) = -Pi.single a (-Complex.I) := by
      funext b
      by_cases hb : b = a
      · rw [hb]
        simp [Complex.conj_I]
      · simp [Pi.single_eq_of_ne hb]
    rw [hY, cd_adj (h τ), hst, cd_neg, Matrix.mul_neg, neg_add_cancel]
  have hZ : x₀ τ * Matrix.single a a (1 : ℂ) * (x₀ τ)⁻¹ = cd (x₀ τ) (Pi.single a 1) := by
    unfold cd
    rw [Matrix.diagonal_single]
  have hconj : conjH (Hm τ) (cd (x₀ τ) (Pi.single a 1)) = -cd (x₀ τ) (Pi.single a 1) := by
    rw [conjH_cd (h τ)]
    congr 2
    funext b
    by_cases hb : b = a
    · rw [hb]
      simp
    · simp [Pi.single_eq_of_ne hb]
  have hcoef : (1 / (2 * Complex.I)) • (cd (x₀ τ) (Pi.single a 1) - -cd (x₀ τ) (Pi.single a 1)) = Y := by
    have hI : (1 / (2 * Complex.I)) * 2 = -Complex.I := by
      rw [one_div, mul_inv, mul_comm (2 : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one, Complex.inv_I]
    rw [sub_neg_eq_add, ← two_smul ℂ, smul_smul, hI, hY, cd_smul]
    congr 1
    funext b
    by_cases hb : b = a
    · rw [hb]
      simp
    · simp [Pi.single_eq_of_ne hb]
  have hd : ∀ v ∈ UG Hm, Complex.I * der τ Y f v = (w τ a : ℂ) * f v := by
    intro v hv
    have hkv := hk τ a a le_rfl v hv
    rw [if_pos rfl, hZ] at hkv
    unfold derC at hkv
    rw [hconj, add_neg_cancel, smul_zero, der_zero', zero_add, hcoef] at hkv
    exact hkv
  have hψ : ∀ v ∈ UG Hm,
      HasDerivAt (fun r : ℝ => f (v * S r)) (Complex.I * (w τ a : ℂ) * f v) 0 := by
    intro v hv
    have hsm := hs 1 (fun _ => τ) (fun _ => Y) (fun _ => hYlie) v hv
    have hneg : (fun r : ℝ => f (v * S (-r))) =
        (fun t : Fin 1 → ℝ => f (v * (List.ofFn fun i =>
          (Pi.mulSingle ((fun _ : Fin 1 => τ) i) (NormedSpace.exp (t i • (fun _ : Fin 1 => Y) i)) : ι → Mt n)).prod)) ∘
          (fun r : ℝ => fun _ : Fin 1 => r) := by
      funext r
      simp [Function.comp, List.ofFn_succ, hexp]
    have hdn : Differentiable ℝ (fun r : ℝ => f (v * S (-r))) := by
      rw [hneg]
      exact (hsm.differentiable (by simp)).comp (differentiable_pi.2 fun _ => differentiable_id)
    have hdiff : Differentiable ℝ (fun r : ℝ => f (v * S r)) := by
      have h3 : (fun r : ℝ => f (v * S r)) = (fun r : ℝ => f (v * S (-r))) ∘ Neg.neg := by
        funext r
        simp only [Function.comp, neg_neg]
      rw [h3]
      exact hdn.comp differentiable_neg
    have hder : deriv (fun r : ℝ => f (v * S r)) 0 = Complex.I * (w τ a : ℂ) * f v := by
      have h1 := hd v hv
      have h2 : der τ Y f v = -deriv (fun r : ℝ => f (v * S r)) 0 := by
        unfold der
        simp only [hexp]
        have h4 := deriv_comp_neg (fun r : ℝ => f (v * S r)) 0
        simp only [neg_zero] at h4
        exact h4
      rw [h2] at h1
      linear_combination Complex.I * h1 + deriv (fun r : ℝ => f (v * S r)) 0 * Complex.I_sq
    rw [← hder]
    exact (hdiff 0).hasDerivAt
  have hφ : ∀ r : ℝ, HasDerivAt (fun r : ℝ => f (u * S r)) (Complex.I * (w τ a : ℂ) * f (u * S r)) r := by
    intro r
    have h1 := hψ (u * S r) (hS_mem u hu r)
    have h3 : HasDerivAt (fun x : ℝ => f (u * S r * S (x - r))) (Complex.I * (w τ a : ℂ) * f (u * S r)) r :=
      HasDerivAt.comp_sub_const (f := fun r' : ℝ => f (u * S r * S r')) r r (by rw [sub_self]; exact h1)
    have h2 : (fun x : ℝ => f (u * S r * S (x - r))) = fun x : ℝ => f (u * S x) := by
      funext x
      rw [mul_assoc, ← hS_add, show r + (x - r) = x by ring]
    rw [h2] at h3
    exact h3
  have hg : ∀ r : ℝ, HasDerivAt (fun r : ℝ => Complex.exp (-(Complex.I * (w τ a : ℂ) * r)) * f (u * S r)) 0 r := by
    intro r
    have he : HasDerivAt (fun r : ℝ => Complex.exp (-(Complex.I * (w τ a : ℂ) * r)))
        (Complex.exp (-(Complex.I * (w τ a : ℂ) * r)) * (-(Complex.I * (w τ a : ℂ) * ((1 : ℝ) : ℂ)))) r :=
      (((hasDerivAt_id r).ofReal_comp).const_mul (Complex.I * (w τ a : ℂ))).neg.cexp
    refine (he.mul (hφ r)).congr_deriv ?_
    push_cast
    ring
  have hdg : Differentiable ℝ (fun r : ℝ => Complex.exp (-(Complex.I * (w τ a : ℂ) * r)) * f (u * S r)) :=
    fun x => (hg x).differentiableAt
  have hdg' : ∀ x, deriv (fun r : ℝ => Complex.exp (-(Complex.I * (w τ a : ℂ) * r)) * f (u * S r)) x = 0 :=
    fun x => (hg x).deriv
  have hgc : Complex.exp (-(Complex.I * (w τ a : ℂ) * t)) * f (u * S t) = f u := by
    refine (is_const_of_deriv_eq_zero hdg hdg' t 0).trans ?_
    simp [hS0]
  have hfin : torEl x₀ (Pi.single τ (Pi.single a t)) = S t := by rw [hSdef]
  rw [hfin, torCh_single]
  have hinv : Complex.exp ((w τ a : ℂ) * ((t : ℂ) * Complex.I)) * Complex.exp (-(Complex.I * (w τ a : ℂ) * t)) = 1 := by
    rw [← Complex.exp_add, show (w τ a : ℂ) * ((t : ℂ) * Complex.I) + -(Complex.I * (w τ a : ℂ) * t) = 0 by ring,
      Complex.exp_zero]
  calc f (u * S t) = Complex.exp ((w τ a : ℂ) * ((t : ℂ) * Complex.I)) *
        (Complex.exp (-(Complex.I * (w τ a : ℂ) * t)) * f (u * S t)) := by rw [← mul_assoc, hinv, one_mul]
    _ = _ := by rw [hgc]
end GlobalTheory.HolDict.TorusLaw
