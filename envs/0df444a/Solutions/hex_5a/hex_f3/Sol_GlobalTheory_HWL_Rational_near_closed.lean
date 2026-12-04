-- Prove2me | solution 1 for GlobalTheory.HWL.Rational.near_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:05:39.910699+00:00
-- url     : https://prove2.me/submissions/58f4de81-b50b-48cc-9d05-5bc746eba13e

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_f6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixFrobeniusSubOneBijectiveModSubring
import Definitions.hex_6f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicClosed
import Theorems.hex_ff.hex_e5.Thm_GlobalTheory_HWL_Rational_exists_tail
import Theorems.hex_a1.hex_30.Thm_GlobalTheory_HWL_Rational_near_series
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_c9.hex_37.Thm_GlobalTheory_Decompl_Near_neg
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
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
attribute [local simp] GlobalTheory.Decompl.crd_tmul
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Decompl
namespace GlobalTheory.HWL.Rational
section Abstract
variable {R E B : Type} [CommRing R] [CommRing E] [CommRing B] {p : ℕ}
variable {O : Type} [CommRing O] {n : ℕ}
private theorem near_mono_lemma_2 {A : Type} [CommRing A] (ι : A →+* R) (τ : A) {m : ℕ} {x : R}
    (h : Near ι p (ι τ) (m + 1) x) : Near ι p (ι τ) m x := by
  obtain ⟨a, r, hx⟩ := h
  exact ⟨τ * a, r, by rw [hx, map_mul, pow_succ]; ring⟩
end Abstract
end GlobalTheory.HWL.Rational
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Decompl
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Rational
variable {R E B : Type} [CommRing R] [CommRing E] [CommRing B] {p : ℕ}
variable {O : Type} [CommRing O] {n : ℕ}
namespace GlobalTheory.HWL.Rational
theorem _root_.solution (ι : B →+* R) (io : LetA O n →+* B) (al : LetA O n →+* E) (j : E →+* R)
    (hj : ∀ a, j (al a) = ι (io a)) (hu : IsUnit (ι (io letπ)))
    (hd : ∀ e, ∃ a m r, e * al (letπ ^ m) - al a = (p : E) * r)
    (hnear : ∀ x : R, (∀ m, Near ι p (ι (io letπ)) m x) → ∃ r, x = (p : R) * r)
    (h0 : ∀ c : ZMod n → O, Near ι p (ι (io letπ)) 1 (ι (io fun i => PowerSeries.C (c i))) →
      ∀ i, (p : O) ∣ c i) (x : R) (hx : ∀ m, ∃ e, Near ι p (ι (io letπ)) m (x - j e)) :
    ∃ e r, x - j e = (p : R) * r := by
  obtain ⟨u, hu'⟩ := hu
  have key : ∀ (e : E) (m : ℕ), Near ι p (ι (io letπ)) m (j e) →
      ∃ a1 r, j e = ι (io (letπ ^ m * a1)) + (p : R) * r := by
    intro e m hm
    obtain ⟨a, k, r, her⟩ := hd e
    obtain ⟨b, r2, hb⟩ := hm
    have E1 : j e * ι (io letπ) ^ k = ι (io a) + (p : R) * j r := by
      have h1 := congrArg j her
      simp only [map_sub, map_mul, map_natCast, hj, map_pow] at h1
      linear_combination h1
    obtain ⟨a1, a2, ha⟩ := near_series ι io ⟨u, hu'⟩ h0 (m + k) a
      ⟨b, r2 * ι (io letπ) ^ k - j r, by linear_combination -E1 + ι (io letπ) ^ k * hb⟩
    have E2 := congrArg (fun z => ι (io z)) ha
    simp only [map_add, map_mul, map_pow, map_natCast] at E2
    have hV : (↑u⁻¹ : R) ^ k * ι (io letπ) ^ k = 1 := by
      rw [← mul_pow, ← hu', Units.inv_mul, one_pow]
    refine ⟨a1, ↑u⁻¹ ^ k * (ι (io a2) + j r), ?_⟩
    simp only [map_mul, map_pow]
    linear_combination (↑u⁻¹ : R) ^ k * E1 + (↑u⁻¹ : R) ^ k * E2 - j e * hV +
      ι (io letπ) ^ m * ι (io a1) * hV
  choose e he using hx
  have hstep : ∀ m, ∃ b r, j (e (m + 1) - e m) = ι (io (letπ ^ m * b)) + (p : R) * r := by
    intro m
    apply key
    have h2 : j (e (m + 1) - e m) = (x - j (e m)) + -(x - j (e (m + 1))) := by
      rw [map_sub]; ring
    rw [h2]
    exact Near.add (he m) (Near.neg (near_mono_lemma_2 ι (io letπ) (he (m + 1))))
  choose b r hbr using hstep
  obtain ⟨σ, hσ⟩ := exists_tail b
  obtain ⟨r0, hr0⟩ := hnear (x - j (e 0) - ι (io σ)) fun M => by
    obtain ⟨tM, htM⟩ := hσ M
    have S0 : ∑ k ∈ Finset.range M, (j (e (k + 1)) - j (e k)) = j (e M) - j (e 0) :=
      Finset.sum_range_sub (fun k => j (e k)) M
    have S1 : j (e M) - j (e 0) = ι (io (∑ k ∈ Finset.range M, letπ ^ k * b k)) +
        (p : R) * ∑ k ∈ Finset.range M, r k := by
      rw [← S0, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [← map_sub]; exact hbr k
    have H := congrArg (fun z => ι (io z)) htM
    simp only [map_sub, map_mul, map_pow] at H
    have hy : x - j (e 0) - ι (io σ) = (x - j (e M)) + (ι (io letπ) ^ M * ι (io (-tM)) +
        (p : R) * ∑ k ∈ Finset.range M, r k) := by
      rw [map_neg, map_neg]
      linear_combination S1 - H
    rw [hy]
    exact Near.add (he M) ⟨io (-tM), _, rfl⟩
  refine ⟨e 0 + al σ, r0, ?_⟩
  rw [map_add, hj]
  linear_combination hr0
end GlobalTheory.HWL.Rational
