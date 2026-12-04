-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.g_not_mem_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:36:00.513374+00:00
-- url     : https://prove2.me/submissions/dd5957e0-0c7a-4b17-afd3-d1f8ffda89a0

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_cc.hex_e0.Thm_Formalism_L2_Col_ChainCounts_mem_of_mem_divs
import Theorems.hex_19.hex_bf.Thm_Formalism_L2_Col_ChainCounts_conjO_conjO
import Theorems.hex_84.hex_13.Thm_Formalism_L2_Col_ChainCounts_absNorm_natCast
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4d.hex_27.Thm_Formalism_L2_Col_mem_of_mem_divs
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
open Classical
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col.ChainCounts
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (i : Fin 2) {P0 : HeightOneSpectrum (𝓞 X.E)} (hP0 : P0 ∈ Pr.vG i) :
    ((Pr.g i : ℕ) : 𝓞 X.E) ∉ P0.asIdeal ^ 2 := by
  intro hsq
  have hgp : (Pr.g i).Prime := hPr.g_prime i
  have hπ : ∀ P ∈ Pr.vG i, X.conjO (Pr.piG i) ∈ P.asIdeal := fun P hP => mem_of_mem_divs hP
  have hgσ : X.conjO ((Pr.g i : ℕ) : 𝓞 X.E) = ((Pr.g i : ℕ) : 𝓞 X.E) := map_natCast _ _
  have hgmem : ∀ P ∈ Pr.vG i, ((Pr.g i : ℕ) : 𝓞 X.E) ∈ P.asIdeal := by
    intro P hP
    rw [← hPr.piG_norm i]
    exact Ideal.mul_mem_left _ _ (hπ P hP)
  have hne0 : ((Pr.g i : ℕ) : 𝓞 X.E) ≠ 0 := Nat.cast_ne_zero.2 hgp.ne_zero
  set A : Finset (Ideal (𝓞 X.E)) := (Pr.vG i).image fun P => P.asIdeal with hA
  set B : Finset (Ideal (𝓞 X.E)) := (Pr.vG i).image fun P => P.asIdeal.comap X.conjO with hB
  have hT : ∀ Q ∈ A ∪ B, ((Pr.g i : ℕ) : 𝓞 X.E) ∈ Q ∧ Q.IsMaximal := by
    intro Q hQ
    rcases Finset.mem_union.1 hQ with hQA | hQB
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQA
      exact ⟨hgmem P hP, P.isMaximal⟩
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQB
      have hm : ((Pr.g i : ℕ) : 𝓞 X.E) ∈ P.asIdeal.comap X.conjO := by
        rw [Ideal.mem_comap, hgσ]
        exact hgmem P hP
      have : (P.asIdeal.comap X.conjO).IsPrime := Ideal.IsPrime.comap _
      refine ⟨hm, Ideal.IsPrime.isMaximal this ?_⟩
      intro hbot
      rw [hbot] at hm
      exact hne0 ((Submodule.mem_bot _).1 hm)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro Q hQA hQB
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQA
    obtain ⟨P', hP', he⟩ := Finset.mem_image.1 hQB
    have h1 : Pr.piG i ∈ P.asIdeal := by
      rw [← he, Ideal.mem_comap]
      exact hπ P' hP'
    have h2 := hπ P hP
    obtain ⟨a, b, hab⟩ := hPr.piG_cop i
    apply P.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← hab]
    exact add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
  have hcardA : A.card = X.f := by
    rw [hA, Finset.card_image_of_injective _ (fun P P' h => HeightOneSpectrum.ext h), hPr.vG_card i]
  have hcardB : B.card = X.f := by
    rw [hB, Finset.card_image_of_injective _ ?_, hPr.vG_card i]
    intro P P' h
    apply HeightOneSpectrum.ext
    ext x
    have := congrArg (fun I : Ideal (𝓞 X.E) => X.conjO x ∈ I) h
    simpa [Ideal.mem_comap, conjO_conjO] using this
  have hcardT : (A ∪ B).card = 2 * X.f := by
    rw [Finset.card_union_of_disjoint hdisj, hcardA, hcardB]
    ring
  have hP0T : P0.asIdeal ∈ A ∪ B := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP0)
  have hdvd : ∏ Q ∈ A ∪ B, (if Q = P0.asIdeal then Q ^ 2 else Q) ∣ Ideal.span {((Pr.g i : ℕ) : 𝓞 X.E)} := by
    apply Finset.prod_dvd_of_coprime
    · intro Q hQ Q' hQ' hne
      have hc : IsCoprime Q Q' :=
        Ideal.isCoprime_iff_sup_eq.2 (Ideal.IsMaximal.coprime_of_ne (hT Q hQ).2 (hT Q' hQ').2 hne)
      simp only [Function.onFun]
      split_ifs
      · exact hc.pow
      · exact hc.pow_left
      · exact hc.pow_right
      · exact hc
    · intro Q hQ
      rw [Ideal.dvd_span_singleton]
      split_ifs with h
      · rw [h]
        exact hsq
      · exact (hT Q hQ).1
  have hgQ : ∀ Q ∈ A ∪ B, Pr.g i ∣ Ideal.absNorm Q := by
    intro Q hQ
    have h1 : Ideal.absNorm Q ∣ (Pr.g i) ^ (2 * X.f) := by
      rw [← absNorm_natCast hX]
      exact map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.2 (hT Q hQ).1)
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hgp).1 h1
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [pow_zero, Ideal.absNorm_eq_one_iff] at hk
      exact (hT Q hQ).2.ne_top hk
    rw [hk]
    exact dvd_pow_self _ hk0
  have h2 : (Pr.g i) ^ (2 * X.f) * Pr.g i ∣ Ideal.absNorm (Ideal.span {((Pr.g i : ℕ) : 𝓞 X.E)}) := by
    refine dvd_trans ?_ (map_dvd Ideal.absNorm hdvd)
    rw [map_prod]
    have e1 : (Pr.g i) ^ (2 * X.f) * Pr.g i = ∏ Q ∈ A ∪ B, (Pr.g i * if Q = P0.asIdeal then Pr.g i else 1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcardT, Finset.prod_ite_eq', if_pos hP0T]
    rw [e1]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun Q hQ => ?_
    split_ifs with h
    · rw [map_pow, sq]
      exact mul_dvd_mul (hgQ Q hQ) (hgQ Q hQ)
    · rw [mul_one]
      exact hgQ Q hQ
  rw [absNorm_natCast hX, ← pow_succ, Nat.pow_dvd_pow_iff_le_right hgp.one_lt] at h2
  omega
end Formalism.L2.Col.ChainCounts
