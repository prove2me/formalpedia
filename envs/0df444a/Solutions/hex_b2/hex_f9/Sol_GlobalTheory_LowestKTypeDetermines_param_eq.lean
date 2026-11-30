-- Prove2me | solution 1 for GlobalTheory.LowestKTypeDetermines.param_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:24:14.958412+00:00
-- url     : https://prove2.me/submissions/3392291e-3640-4bb0-a38a-fc034fd2ad01

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Theorems.hex_a3.hex_10.Thm_GlobalTheory_LowestKTypeDetermines_uEquiv_symm
import Theorems.hex_9a.hex_f0.Thm_GlobalTheory_LowestKTypeDetermines_exists_ktype_of_uEquiv
import Theorems.hex_34.hex_be.Thm_GlobalTheory_LowestKTypeDetermines_lt_of_perm_lt
import Theorems.hex_ba.hex_8d.Thm_GlobalTheory_LowestKTypeDetermines_ktype_perm
import Theorems.hex_6c.hex_22.Thm_GlobalTheory_LowestKTypeDetermines_rhoC_perm
import Theorems.hex_f6.hex_c4.Thm_GlobalTheory_LowestKTypeDetermines_lowK_add
import Theorems.hex_fc.hex_ec.Thm_GlobalTheory_LowestKTypeDetermines_strictAnti_add_rho
import Theorems.hex_c3.hex_af.Thm_GlobalTheory_LowestKTypeDetermines_nsq_add_cone
import Theorems.hex_9f.hex_36.Thm_GlobalTheory_LowestKTypeDetermines_eq_zero_of_nsq
import Theorems.hex_55.hex_3a.Thm_GlobalTheory_LowestKTypeDetermines_nsq_comp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_57.hex_70.Thm_Formalism_REAL_rhoStd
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.LowestKTypeDetermines
variable {n : ℕ} {ε ε' : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {τ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}
namespace GlobalTheory.LowestKTypeDetermines
theorem _root_.solution {lam mu : Fin n → ℝ} (hl : IsHCParam lam) (hm : IsHCParam mu) (hσ : IsDS ε lam σ)
    (s : Equiv.Perm (Fin n)) (hs : ∀ a b, a < b → ε (s a) = ε (s b) → s a < s b) (hτ : IsHCDS (ε ∘ s) mu τ)
    (he : UEquiv (ε ∘ s) (fun g => σ (g.submatrix s.symm s.symm)) τ) : s = 1 ∧ mu = lam := by
  obtain ⟨-, -, -, -, -, ⟨S, hS⟩, hmin⟩ := hσ
  obtain ⟨-, -, h1, h2⟩ := hτ
  obtain ⟨S₁, hS₁⟩ := exists_ktype_of_uEquiv he
    ⟨S, ktype_perm (ε' := ε ∘ s) s (fun _ => rfl) hs (fun _ => rfl) hS⟩
  obtain ⟨c, hc, e⟩ := h2 _ _ hS₁
  obtain ⟨S₂, hS₂⟩ := exists_ktype_of_uEquiv (uEquiv_symm he) h1.exists
  have h3 := hmin _ _ (ktype_perm (ε := ε ∘ s) (ε' := ε) (σ' := σ) s.symm (fun a => by simp)
    (fun a b hab h => lt_of_perm_lt hs (by simpa using hab) h)
    (fun g => by simp [Matrix.submatrix_submatrix]) hS₂)
  unfold vNormSq at h3
  have e1 : (lowK (ε ∘ s) mu ∘ s.symm + (2 : ℝ) • rhoC ε) ∘ s = mu + Formalism.QuantumDeterminants.rhoStd n := by
    rw [← lowK_add (ε ∘ s), rhoC_perm s hs]
    funext a
    simp
  have e2 : (lam + Formalism.QuantumDeterminants.rhoStd n) ∘ s = mu + Formalism.QuantumDeterminants.rhoStd n + ∑ a, ∑ b, (c a b : ℝ) • root a b := by
    rw [← lowK_add (ε ∘ s) mu, add_right_comm, ← e, ← lowK_add ε lam, rhoC_perm s hs]
    rfl
  rw [lowK_add, ← nsq_comp s, ← nsq_comp s (_ + (2 : ℝ) • rhoC ε), e1, e2] at h3
  have h4 := nsq_add_cone (strictAnti_add_rho hm.1).antitone hc
  rw [eq_zero_of_nsq (x := ∑ a, ∑ b, (c a b : ℝ) • root a b) (by linarith), add_zero] at e2
  have h5 : StrictMono s := fun a b hab => by
    have := strictAnti_add_rho hm.1 hab
    rw [← e2] at this
    exact (strictAnti_add_rho hl.1).lt_iff_gt.1 this
  have h6 : s = 1 := by
    have := Subsingleton.elim (h5.orderIsoOfSurjective _ s.surjective) (OrderIso.refl _)
    exact Equiv.ext fun a => DFunLike.congr_fun this a
  subst h6
  exact ⟨rfl, (add_right_cancel (e2 : lam + Formalism.QuantumDeterminants.rhoStd n = mu + Formalism.QuantumDeterminants.rhoStd n)).symm⟩
end GlobalTheory.LowestKTypeDetermines
