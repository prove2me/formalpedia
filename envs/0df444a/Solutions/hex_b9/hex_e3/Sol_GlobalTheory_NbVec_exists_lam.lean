-- Prove2me | solution 1 for GlobalTheory.NbVec.exists_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:36:18.741133+00:00
-- url     : https://prove2.me/submissions/cd616d29-45da-4f24-ae7d-7eb06ec7de00

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_1e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTransvectionVectorsNeighbour
import Theorems.hex_9b.hex_bf.Thm_GlobalTheory_NbVec_int_of_mul
import Theorems.hex_f9.hex_bc.Thm_GlobalTheory_NbVec_exists_mul_notMem
import Theorems.hex_30.hex_81.Thm_GlobalTheory_NbVec_exists_nat
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_NbVec_IntE_mul
import Theorems.hex_b2.hex_47.Thm_GlobalTheory_NbVec_intE_coe
import Theorems.hex_4f.hex_c4.Thm_GlobalTheory_NbVec_conj_notMem
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_08.hex_38.Thm_GlobalTheory_InertSign_conj_conj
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.NbVec
namespace GlobalTheory.NbVec
theorem _root_.solution {D : D7} {q : ℕ} (hq : q.Prime) {P : Ideal (𝓞 D.host.E)} (hP : P.IsMaximal) (hP0 : P ≠ ⊥)
    (hσ : ∀ a ∈ P, sgO D a ∈ P) {w : 𝓞 D.host.E} (hw1 : w + sgO D w = 1)
    (hw : ∀ Q : Ideal (𝓞 D.host.E), Q.IsPrime → (q : 𝓞 D.host.E) ∈ Q → w - sgO D w ∉ Q)
    {c : 𝓞 D.host.E} (hc : c ∉ P)
    (hcQ : ∀ Q : Ideal (𝓞 D.host.E), Q.IsPrime → (q : 𝓞 D.host.E) ∈ Q → Q ≠ P → c ∈ Q)
    {θ α β : D.host.E} (h : ∀ p ∈ P, IntE D ((p : D.host.E) * θ)) (hθ : ¬ IntE D θ)
    (hα : IntE D α) (hβ : IntE D β) (hα' : D.host.conj α = α) (hβ' : D.host.conj β = β) :
    ∃ (lam : D.host.E) (m : ℕ),
      lam + D.host.conj lam + lam * D.host.conj lam *
        ((c : D.host.E) * D.host.conj c * (α + θ + D.host.conj θ + β)) = 0 ∧ Nat.Coprime m q ∧
      (∃ p ∈ P, (m : D.host.E) * lam = (p : D.host.E)) ∧
      ∃ p ∈ P, (m : D.host.E) * (1 + lam * ((c : D.host.E) * D.host.conj c * (α + θ))) = (p : D.host.E) := by
  obtain ⟨a, rfl⟩ := hα
  obtain ⟨b, rfl⟩ := hβ
  set N : 𝓞 D.host.E := c * sgO D c with hN
  have hNE : (N : D.host.E) = (c : D.host.E) * D.host.conj c := rfl
  have hNP : N ∉ P := fun hn => (hP.isPrime.mem_or_mem hn).elim hc (conj_notMem hσ hc)
  set s : 𝓞 D.host.E := (w - sgO D w) - w * (N * (a + b)) with hs
  have hsE : (s : D.host.E) = ((w : D.host.E) - D.host.conj w) -
      (w : D.host.E) * ((c : D.host.E) * D.host.conj c * (algebraMap _ D.host.E a + algebraMap _ D.host.E b)) := rfl
  obtain ⟨μ, hμ⟩ : ∃ μ : D.host.E, μ = (s : D.host.E) - (N : D.host.E) * θ := ⟨_, rfl⟩
  have hμP : ∀ p ∈ P, IntE D ((p : D.host.E) * μ) := fun p hp => by
    rw [hμ, mul_sub, mul_left_comm]
    exact IntE.sub (IntE.mul (intE_coe D p) (intE_coe D s)) (IntE.mul (intE_coe D N) (h p hp))
  have hμn : ¬ IntE D μ := fun hi => hθ <| int_of_mul hP h hNP <| by
    have := IntE.sub (intE_coe D s) hi
    rwa [hμ, sub_sub_cancel] at this
  have hμ0 : μ ≠ 0 := fun h0 => hμn (h0 ▸ zero_mem _)
  have hμ0' : D.host.conj μ ≠ 0 := (map_ne_zero _).2 hμ0
  have hw1E : (w : D.host.E) + D.host.conj w = 1 := congrArg (algebraMap (𝓞 D.host.E) D.host.E) hw1
  have htr : μ + D.host.conj μ + (c : D.host.E) * D.host.conj c *
      (algebraMap _ D.host.E a + θ + D.host.conj θ + algebraMap _ D.host.E b) = 0 := by
    rw [hμ, hsE, hNE]
    simp only [map_sub, map_mul, map_add, conj_conj, hα', hβ']
    linear_combination (-((c : D.host.E) * D.host.conj c *
      (algebraMap _ D.host.E a + algebraMap _ D.host.E b))) * hw1E
  obtain ⟨m, hm, r, hr⟩ := exists_nat hq μ (by
    intro Q hQ hqQ
    by_cases hQP : Q = P
    · obtain ⟨p, -, a', ha', e⟩ := exists_mul_notMem hP0 hμP hμn
      exact ⟨p, a', hQP ▸ ha', e⟩
    · have hnle : ¬ P ≤ Q := fun hle => hQP (hP.eq_of_le hQ.ne_top hle).symm
      obtain ⟨p, hp, hpQ⟩ := Set.not_subset.1 hnle
      obtain ⟨t, ht⟩ := h p hp
      have ht' : (t : D.host.E) = (p : D.host.E) * θ := ht
      have hNQ : N ∈ Q := Q.mul_mem_right _ (hcQ Q hQ hqQ hQP)
      refine ⟨p, p * s - N * t, fun hmem => ?_, ?_⟩
      · have h1 : p * (w - sgO D w) ∈ Q := by
          have : p * (w - sgO D w) = (p * s - N * t) + N * (t + p * w * (a + b)) := by rw [hs]; ring
          rw [this]
          exact Q.add_mem hmem (Q.mul_mem_right _ hNQ)
        exact (hQ.mem_or_mem h1).elim hpQ (hw Q hQ hqQ)
      · have : ((p * s - N * t : 𝓞 D.host.E) : D.host.E) = (p : D.host.E) * s - (N : D.host.E) * t := rfl
        rw [this, ht', hμ]; ring)
  have hrP : r ∈ P := by
    by_contra hn
    exact hμn (int_of_mul hP hμP hn (hr ▸ natCast_mem _ m))
  refine ⟨μ⁻¹, m, ?_, hm, ⟨r, hrP, ?_⟩, r * (s + N * a), P.mul_mem_right _ hrP, ?_⟩
  · rw [map_inv₀]
    field_simp
    linear_combination htr
  · rw [hr, mul_assoc, mul_inv_cancel₀ hμ0, mul_one]
  · have : ((r * (s + N * a) : 𝓞 D.host.E) : D.host.E) =
        (r : D.host.E) * ((s : D.host.E) + (N : D.host.E) * algebraMap _ D.host.E a) := rfl
    rw [this, hr, ← hNE, mul_assoc, mul_add μ, ← mul_assoc μ, mul_inv_cancel₀ hμ0, hμ]
    ring
end GlobalTheory.NbVec
