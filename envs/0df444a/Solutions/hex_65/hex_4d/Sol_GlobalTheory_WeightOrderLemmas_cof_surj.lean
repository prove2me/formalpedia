-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.cof_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:11:04.745968+00:00
-- url     : https://prove2.me/submissions/60b9fa20-f62f-4a38-8b34-a5bdf0032c56

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_47.hex_e3.Thm_GlobalTheory_WeightOrderLemmas_irr
import Theorems.hex_d9.hex_40.Thm_GlobalTheory_WeightOrderLemmas_exists_harm_inv
import Theorems.hex_6b.hex_5e.Thm_GlobalTheory_WeightOrderLemmas_NN_map
import Theorems.hex_c6.hex_43.Thm_GlobalTheory_WeightOrderLemmas_NN_le
import Theorems.hex_96.hex_54.Thm_GlobalTheory_WeightOrderLemmas_NN_act
import Theorems.hex_44.hex_f6.Thm_GlobalTheory_WeightOrderLemmas_NN_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
open Formalism.GradedWeylDivisibility GlobalTheory.FrameRead
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution (φ : K →+* ℂ) (a : Row Ix p q → ℕ) (ha : ∀ t, Antitone fun i => a (t, Sum.inl i))
    (hb : ∀ t, Antitone fun i => a (t, Sum.inr i)) (hμ : ∀ t, Antitone (mu h a t))
    {F : MvPolynomial (Ix × Fin n × Fin n) K} (hF : F ∈ tensorLat K K fun t => dualWeyl K n n (mu h a t)) :
    ∃ Q : MvPolynomial (Lt Ix p q n) K, Deg Prod.fst a Q ∧ Inv Q ∧ (∀ i, lp xl yl i Q = 0) ∧
      aeval (val h (gen K n)) Q = F := by
  haveI : CharZero K := φ.charZero
  suffices H : ∃ P : MvPolynomial (Lt Ix p q n) K, Deg Prod.fst a P ∧ Inv P ∧ aeval (val h (gen K n)) P = F by
    obtain ⟨P, h1, h2, rfl⟩ := H
    exact exists_harm_inv h φ h1 h2
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    have := fun t => irr _ (hμ t) (NN h ℚ t a) (NN_le h t a) (NN_ne h t a (ha t) (hb t)) (NN_act h t a) (NN h K t a)
      (fun f hf => NN_map h t a hf) (hf t)
    choose P h1 h2 h3 using this
    refine ⟨∏ t, P t, ?_, ⟨fun s i j hij c => ?_, fun s i j hij c => ?_⟩, ?_⟩
    · convert IsWeightedHomogeneous.prod Finset.univ P (fun t => res t a) fun t _ => h1 t
      funext r
      simp [res]
    · rw [map_prod]
      exact Finset.prod_congr rfl fun t _ => (h2 t).1 s i j hij c
    · rw [map_prod]
      exact Finset.prod_congr rfl fun t _ => (h2 t).2 s i j hij c
    · rw [map_prod]
      exact Finset.prod_congr rfl fun t _ => h3 t
  | zero => exact ⟨0, isWeightedHomogeneous_zero _ _ _, ⟨fun _ _ _ _ _ => map_zero _, fun _ _ _ _ _ => map_zero _⟩, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, h1, h2, h3⟩ := hx
    obtain ⟨Q, k1, k2, k3⟩ := hy
    exact ⟨P + Q, h1.add k1, ⟨fun t i j hij c => by rw [map_add, h2.1 t i j hij, k2.1 t i j hij],
      fun t i j hij c => by rw [map_add, h2.2 t i j hij, k2.2 t i j hij]⟩, by rw [map_add, h3, k3]⟩
  | smul c x _ hx =>
    obtain ⟨P, h1, h2, h3⟩ := hx
    exact ⟨c • P, (weightedHomogeneousSubmodule K _ _).smul_mem c h1,
      ⟨fun t i j hij c => by rw [map_smul, h2.1 t i j hij], fun t i j hij c => by rw [map_smul, h2.2 t i j hij]⟩,
      by rw [map_smul, h3]⟩
end GlobalTheory.WeightOrderLemmas
