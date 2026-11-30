-- Prove2me | solution 1 for GlobalTheory.SelectIdem.exists_select
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:19:20.554763+00:00
-- url     : https://prove2.me/submissions/522bcbeb-45cc-410f-a6ba-5993e8fdf2a2

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_8c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCmIdempotentsSelectConjugatePrimes
import Theorems.hex_c5.hex_1e.Thm_GlobalTheory_SelectIdem_dvd_of_locDvd
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb
import Theorems.hex_d8.hex_fd.Thm_GlobalTheory_SelectIdem_LocDvd_of_dvd
import Theorems.hex_d0.hex_7b.Thm_GlobalTheory_SelectIdem_LocDvd_of_not_mem
import Theorems.hex_12.hex_59.Thm_GlobalTheory_SelectIdem_exists_loc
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.SelectIdem
variable {R : Type*} [CommRing R]
namespace GlobalTheory.SelectIdem
theorem _root_.solution [IsDedekindDomain R] [CharZero R] {G : Type*} [Group G]
    [MulSemiringAction G R] (c : G) (hc : c * c = 1) :
    ∃ e : ℕ → R, (∀ N m : ℕ, 0 < N → 0 < m → (N : R) ∣ e (N * m) - e N) ∧
      (∀ N : ℕ, 0 < N → (N : R) ∣ e N * e N - e N ∧ (N : R) ∣ e N * (c • e N)) ∧
      ∀ N : ℕ, 0 < N →
        ((∀ P : Ideal R, P.IsMaximal → (N : R) ∈ P → c • P = P) → (N : R) ∣ e N + c • e N) ∧
        ((∀ P : Ideal R, P.IsMaximal → (N : R) ∈ P → c • P ≠ P) →
          (N : R) ∣ 1 - (e N + c • e N)) := by
  let T : Ideal R → Prop := fun P => WellOrderingRel P (c • P)
  have hcc : ∀ P : Ideal R, c • c • P = P := fun P => by rw [smul_smul, hc, one_smul]
  have hT1 : ∀ P, T P → ¬ T (c • P) := fun P h1 h2 => by
    simp only [T, hcc] at h1 h2
    exact asymm h1 h2
  have hT2 : ∀ P, c • P ≠ P → ¬ T P → T (c • P) := fun P h1 h2 => by
    simp only [T, hcc] at h2 ⊢
    rcases trichotomous_of WellOrderingRel P (c • P) with h | h | h
    · exact (h2 h).elim
    · exact (h1 h.symm).elim
    · exact h
  have hT3 : ∀ P, c • P = P → ¬ T P := fun P h1 h2 => hT1 P h2 (h1.symm ▸ h2)
  have hex : ∀ N : ℕ, ∃ ε : R, 0 < N →
      ∀ P : Ideal R, P.IsMaximal → LocDvd P (N : R) (ε - if T P then 1 else 0) := fun N => by
    by_cases hN : 0 < N
    · obtain ⟨ε, h⟩ := exists_loc (n := (N : R)) (by exact_mod_cast hN.ne') T
      exact ⟨ε, fun _ => h⟩
    · exact ⟨0, fun h => (hN h).elim⟩
  choose e he using hex
  have he' : ∀ N : ℕ, 0 < N → ∀ P : Ideal R, P.IsMaximal →
      LocDvd P (N : R) (c • e N - if T (c • P) then 1 else 0) := fun N hN P hP => by
    have hP' : (c • P).IsMaximal := by
      rcases Ideal.map_eq_top_or_isMaximal_of_surjective (MulSemiringAction.toRingHom G R c)
        (MulAction.surjective c) hP with h | h
      · exact absurd h (Ideal.IsPrime.smul (H := hP.isPrime) c).ne_top
      · exact h
    obtain ⟨s, hs, t, ht⟩ := he N hN _ hP'
    refine ⟨c • s, fun h => hs ?_, c • t, ?_⟩
    · have := Ideal.smul_mem_pointwise_smul c _ _ h
      rwa [smul_smul, hc, one_smul] at this
    · have h := congrArg (MulSemiringAction.toRingHom G R c) ht
      simp only [map_mul, map_sub, map_natCast, MulSemiringAction.toRingHom_apply] at h
      rw [← h]
      split_ifs <;> simp
  refine ⟨e, fun N m hN hm => ?_, fun N hN => ⟨?_, ?_⟩, fun N hN => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine dvd_of_locDvd fun P hP => ?_
    exact LocDvd.comb hP.isPrime 1 (-1)
      ((he (N * m) (Nat.mul_pos hN hm) P hP).of_dvd (by push_cast; exact dvd_mul_right _ _))
      (he N hN P hP) (by ring)
  · refine dvd_of_locDvd fun P hP => ?_
    have h := he N hN P hP
    by_cases hT : T P
    · rw [if_pos hT] at h
      exact LocDvd.comb hP.isPrime (e N) 0 h h (by ring)
    · rw [if_neg hT] at h
      exact LocDvd.comb hP.isPrime (e N - 1) 0 h h (by ring)
  · refine dvd_of_locDvd fun P hP => ?_
    have h := he N hN P hP
    have h' := he' N hN P hP
    by_cases hT : T P
    · rw [if_neg (hT1 P hT)] at h'
      exact LocDvd.comb hP.isPrime (e N) 0 h' h' (by ring)
    · rw [if_neg hT] at h
      exact LocDvd.comb hP.isPrime (c • e N) 0 h h (by ring)
  · refine dvd_of_locDvd fun P hP => ?_
    by_cases hNP : (N : R) ∈ P
    · have h1 := he N hN P hP
      have h2 := he' N hN P hP
      have h3 := h P hP hNP
      rw [h3] at h2
      rw [if_neg (hT3 P h3)] at h1 h2
      exact LocDvd.comb hP.isPrime 1 1 h1 h2 (by ring)
    · exact LocDvd.of_not_mem hNP _
  · refine dvd_of_locDvd fun P hP => ?_
    by_cases hNP : (N : R) ∈ P
    · have h1 := he N hN P hP
      have h2 := he' N hN P hP
      have h3 := h P hP hNP
      by_cases hT : T P
      · rw [if_pos hT] at h1
        rw [if_neg (hT1 P hT)] at h2
        exact LocDvd.comb hP.isPrime (-1) (-1) h1 h2 (by ring)
      · rw [if_neg hT] at h1
        rw [if_pos (hT2 P h3 hT)] at h2
        exact LocDvd.comb hP.isPrime (-1) (-1) h1 h2 (by ring)
    · exact LocDvd.of_not_mem hNP _
end GlobalTheory.SelectIdem
