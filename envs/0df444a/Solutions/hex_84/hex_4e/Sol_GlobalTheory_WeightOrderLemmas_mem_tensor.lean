-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.mem_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:47:22.488446+00:00
-- url     : https://prove2.me/submissions/7c74cd46-e615-4b7d-a7ad-5a6140aef404

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_19.hex_d1.Thm_GlobalTheory_WeightOrderLemmas_tens_monomial
import Theorems.hex_c7.hex_98.Thm_GlobalTheory_WeightOrderLemmas_tens_prod
import Theorems.hex_65.hex_51.Thm_GlobalTheory_WeightOrderLemmas_lin_ext
import Theorems.hex_4a.hex_55.Thm_GlobalTheory_WeightOrderLemmas_pev_prod
import Theorems.hex_1b.hex_a8.Thm_GlobalTheory_WeightOrderLemmas_eq_zero_of_pev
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
open Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {S : Type} [Fintype S] [DecidableEq S] {n : ℕ}
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution [Infinite K] (V : S → Submodule K (MvPolynomial (Fin n × Fin n) K))
    (G : MvPolynomial (S × (Fin n × Fin n)) K) (h : ∀ t z, pev t z G ∈ V t) : G ∈ tensorLat K K V := by
  have hπ : ∀ t, ∃ π : Module.End K (MvPolynomial (Fin n × Fin n) K), (∀ f, π f ∈ V t) ∧ ∀ f ∈ V t, π f = f := by
    intro t
    obtain ⟨W, hW⟩ := (V t).exists_isCompl
    exact ⟨(V t).subtype ∘ₗ (V t).linearProjOfIsCompl W hW, fun f => ((V t).linearProjOfIsCompl W hW f).2,
      fun f hf => congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hW ⟨f, hf⟩)⟩
  choose π hπ1 hπ2 using hπ
  have h1 : ∀ t, tens (fun s => if s = t then π s else 1) G = G := by
    intro t
    rw [← sub_eq_zero]
    apply eq_zero_of_pev t
    intro z
    have : (pev t z).toLinearMap ∘ₗ tens (fun s => if s = t then π s else 1) = π t ∘ₗ (pev t z).toLinearMap := by
      apply lin_ext
      intro f
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, tens_prod, pev_prod, map_smul, if_true]
      congr 1
      exact Finset.prod_congr rfl fun s hs => by simp [Finset.ne_of_mem_erase hs]
    have e := congrArg (fun F => F G) this
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at e
    rw [map_sub, e, hπ2 t _ (h t z), sub_self]
  have h2 : ∀ T : Finset S, tens (fun s => if s ∈ T then π s else 1) G = G := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : tens (fun s => if s ∈ (∅ : Finset S) then π s else 1) = LinearMap.id :=
        lin_ext _ _ fun f => by simp [tens_prod]
      rw [this]; rfl
    | insert t T ht ih =>
      have : tens (fun s => if s ∈ insert t T then π s else 1) =
          tens (fun s => if s ∈ T then π s else 1) ∘ₗ tens (fun s => if s = t then π s else 1) := by
        apply lin_ext
        intro f
        simp only [LinearMap.comp_apply, tens_prod]
        refine Finset.prod_congr rfl fun s _ => ?_
        by_cases hs : s = t
        · subst hs; simp [ht]
        · simp [hs]
      rw [this, LinearMap.comp_apply, h1, ih]
  rw [← h2 Finset.univ]
  simp only [Finset.mem_univ, if_true]
  generalize G = F
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial m c =>
    have : (monomial m c : MvPolynomial _ K) = c • monomial m 1 := by simp [smul_monomial]
    rw [this, map_smul, tens_monomial]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun s => hπ1 s _, rfl⟩)
end GlobalTheory.WeightOrderLemmas
