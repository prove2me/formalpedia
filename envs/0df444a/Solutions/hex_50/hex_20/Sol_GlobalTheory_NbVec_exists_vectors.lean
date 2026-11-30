-- Prove2me | solution 1 for GlobalTheory.NbVec.exists_vectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:33:30.391611+00:00
-- url     : https://prove2.me/submissions/59a80949-6792-425e-be67-46fc128a947a

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_1e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTransvectionVectorsNeighbour
import Theorems.hex_9b.hex_bf.Thm_GlobalTheory_NbVec_int_of_mul
import Theorems.hex_36.hex_30.Thm_GlobalTheory_NbVec_exists_sub_mul
import Theorems.hex_d4.hex_ad.Thm_GlobalTheory_NbVec_exists_c
import Theorems.hex_62.hex_12.Thm_GlobalTheory_NbVec_IntE_add
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_NbVec_IntE_mul
import Theorems.hex_b2.hex_47.Thm_GlobalTheory_NbVec_intE_coe
import Theorems.hex_4f.hex_c4.Thm_GlobalTheory_NbVec_conj_notMem
import Theorems.hex_63.hex_38.Thm_GlobalTheory_NbVec_exists_u
import Theorems.hex_b9.hex_e3.Thm_GlobalTheory_NbVec_exists_lam
import Theorems.hex_0e.hex_2b.Thm_GlobalTheory_NbVec_hE_osmul_left
import Theorems.hex_4f.hex_9b.Thm_GlobalTheory_NbVec_hE_osmul_right
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_08.hex_38.Thm_GlobalTheory_InertSign_conj_conj
import Theorems.hex_ad.hex_84.Thm_GlobalTheory_InertSign_conj_hE
import Theorems.hex_67.hex_10.Thm_GlobalTheory_InertSign_hE_add_right
import Theorems.hex_67.hex_f2.Thm_GlobalTheory_InertSign_mem_nbM
import Theorems.hex_1e.hex_a0.Thm_GlobalTheory_InertSign_sd_iff
import Theorems.hex_26.hex_3f.Thm_GlobalTheory_InertSign_sgO_coe
import Theorems.hex_ec.hex_59.Thm_GlobalTheory_TraceOne_exists_trace_one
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
theorem _root_.solution : ∀ (D : D7) (n q : ℕ), q.Prime → ∀ P : Ideal (𝓞 D.host.E), P.IsMaximal → (q : 𝓞 D.host.E) ∈ P → (∀ a ∈ P, sgO D a ∈ P) → ∀ (B : Lat D n) (x : Fin n → D.host.E), SD D B → NbD D P B x → ∃ (b x' : Fin n → D.host.E) (lam : D.host.E) (m : ℕ), B = nbM D B x ⊔ Submodule.span (𝓞 D.host.E) {b} ∧ nbr D B x = nbM D B x ⊔ Submodule.span (𝓞 D.host.E) {x'} ∧ (∀ p ∈ P, p • b ∈ nbM D B x ∧ p • x' ∈ nbM D B x) ∧ ¬ IntE D (hE D b x') ∧ NbD D P B (b + x') ∧ nbM D B (b + x') = nbM D B x ∧ lam + D.host.conj lam + lam * D.host.conj lam * hE D (b + x') (b + x') = 0 ∧ Nat.Coprime m q ∧ (∃ p ∈ P, (m : D.host.E) * lam = (p : D.host.E)) ∧ ∃ p ∈ P, (m : D.host.E) * (1 + lam * hE D b (b + x')) = (p : D.host.E) := by
  intro D n q hq P hP hqP hσ B x hB ⟨hxB, hPx, hxx⟩
  obtain ⟨-, -, hdual⟩ := (sd_iff D B).1 hB
  have hq0 : (q : 𝓞 D.host.E) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
  have hP0 : P ≠ ⊥ := fun h0 => hq0 (by rwa [h0, Ideal.mem_bot] at hqP)
  obtain ⟨w, hw1, hw⟩ := GlobalTheory.TraceOne.exists_trace_one D q hq
  obtain ⟨c, hc, hcQ⟩ := exists_c hP hq0
  have hBB : ∀ y ∈ B, ∀ z ∈ B, IntE D (hE D y z) := fun y hy => (hdual y).1 hy
  have hPy : ∀ y ∈ B, ∀ p ∈ P, IntE D ((p : D.host.E) * hE D y x) := fun y hy p hp => by
    have := hBB y hy _ (hPx _ (hσ p hp))
    rwa [hE_osmul_right, sgO_coe, conj_conj] at this
  obtain ⟨b₀, hb₀, hθ₀⟩ : ∃ b₀ ∈ B, ¬ IntE D (hE D b₀ x) := by
    by_contra hcon
    push_neg at hcon
    exact hxB ((hdual x).2 fun y hy => by
      have := (hcon y hy).conj
      rwa [conj_hE] at this)
  obtain ⟨u, hu, hutr⟩ := exists_u hP hP0 hσ (hw P hP.isPrime hqP) (hPy b₀ hb₀) hθ₀
  obtain ⟨b₁, hb₁, hθ₁, htr₁⟩ : ∃ b₁ ∈ B, ¬ IntE D (hE D b₁ x) ∧ IntE D (hE D b₁ x + D.host.conj (hE D b₁ x)) :=
    ⟨u • b₀, B.smul_mem u hb₀, by rwa [hE_osmul_left], by rwa [hE_osmul_left]⟩
  obtain ⟨lam, m, hlam, hm, h1, h2⟩ := exists_lam hq hP hP0 hσ hw1 hw hc hcQ (hPy b₁ hb₁) hθ₁
    (hBB b₁ hb₁ b₁ hb₁) hxx (conj_hE D _ _) (conj_hE D _ _)
  have hb : c • b₁ ∈ B := B.smul_mem c hb₁
  have hPxM : ∀ p ∈ P, p • x ∈ nbM D B x := fun p hp =>
    ⟨hPx p hp, by rw [hE_osmul_left]; exact IntE.mul (intE_coe D p) hxx⟩
  have hcθ : ¬ IntE D (hE D (c • b₁) x) := fun hi => hθ₁ (int_of_mul hP (hPy b₁ hb₁) hc (by
    rw [hE_osmul_left] at hi; exact hi))
  have hcx : ∀ y ∈ B, IntE D (hE D y (c • x)) ↔ IntE D (hE D y x) := fun y hy => by
    rw [hE_osmul_right]
    exact ⟨fun hi => int_of_mul hP (hPy y hy) (conj_notMem hσ hc) hi, fun hi => IntE.mul (intE_coe D c).conj hi⟩
  obtain ⟨v, p₀, hp₀, e₀⟩ := hP.exists_inv hc
  have hx : x = p₀ • x + v • c • x := by rw [smul_smul, ← add_smul, add_comm, e₀, one_smul]
  have hPcx : ∀ p ∈ P, p • c • x ∈ nbM D B x := fun p hp => by
    rw [smul_smul]; exact hPxM _ (P.mul_mem_right c hp)
  have hsq : hE D (c • b₁ + c • x) (c • b₁ + c • x) = (c : D.host.E) * D.host.conj c *
      (hE D b₁ b₁ + hE D b₁ x + D.host.conj (hE D b₁ x) + hE D x x) := by
    rw [← smul_add, hE_osmul_left, hE_osmul_right, hE_add_left, hE_add_right, hE_add_right, conj_hE]
    ring
  refine ⟨c • b₁, c • x, lam, m, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, hm, h1, ?_⟩
  · refine le_antisymm (fun y hy => ?_) (sup_le (fun y hy => hy.1) ((Submodule.span_singleton_le_iff_mem _ _).2 hb))
    obtain ⟨t, ht⟩ := exists_sub_mul hP hP0 (hPy _ hb) hcθ (hPy y hy)
    refine Submodule.mem_sup.2 ⟨y - t • c • b₁, ⟨B.sub_mem hy (B.smul_mem t hb), ?_⟩, t • c • b₁,
      Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _), sub_add_cancel _ _⟩
    rw [sub_eq_add_neg, ← neg_smul, hE_add_left, hE_osmul_left]
    have e : ((-t : 𝓞 D.host.E) : D.host.E) = -(t : D.host.E) := rfl
    rw [e, neg_mul, ← sub_eq_add_neg]
    exact ht
  · refine le_antisymm (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).2 ?_))
      (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).2 ?_))
    · exact Submodule.mem_sup.2 ⟨_, hPxM p₀ hp₀, _,
        Submodule.smul_mem _ v (Submodule.mem_span_singleton_self _), hx.symm⟩
    · exact Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _))
  · intro p hp
    exact ⟨⟨B.smul_mem p hb, by rw [hE_osmul_left]; exact hPy _ hb p hp⟩, hPcx p hp⟩
  · rw [hcx _ hb]; exact hcθ
  · intro hmem
    have : c • x ∈ B := by simpa using B.sub_mem hmem hb
    exact hxB (hx ▸ B.add_mem (hPx p₀ hp₀) (B.smul_mem v this))
  · intro p hp
    rw [smul_add]
    exact B.add_mem (B.smul_mem p hb) (hPcx p hp).1
  · rw [hsq, add_assoc (hE D b₁ b₁)]
    exact IntE.mul (IntE.mul (intE_coe D c) (intE_coe D c).conj)
      (IntE.add (IntE.add (hBB b₁ hb₁ b₁ hb₁) htr₁) hxx)
  · ext y
    rw [mem_nbM, mem_nbM]
    refine and_congr_right fun hy => ?_
    rw [← hcx y hy, hE_add_right]
    refine ⟨fun hi => ?_, fun hi => IntE.add (hBB y hy _ hb) hi⟩
    have := IntE.sub hi (hBB y hy _ hb)
    rwa [add_sub_cancel_left] at this
  · rw [hsq]; exact hlam
  · obtain ⟨p, hp, e⟩ := h2
    refine ⟨p, hp, ?_⟩
    rw [← e, ← smul_add, hE_osmul_left, hE_osmul_right, hE_add_right]
    ring
end GlobalTheory.NbVec
