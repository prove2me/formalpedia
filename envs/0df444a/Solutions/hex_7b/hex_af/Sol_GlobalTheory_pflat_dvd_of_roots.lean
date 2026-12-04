-- Prove2me | solution 1 for GlobalTheory.pflat_dvd_of_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:35:03.943481+00:00
-- url     : https://prove2.me/submissions/c2a2f278-d6d1-484d-aec2-ac807da90f9c

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_78.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidTowerSurjective
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_46.hex_02.Thm_ReciprocityTheory_PGsh_untilt_ofRoots
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Ideal WittVector
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (A R : Type) [CommRing A] [IsDomain A] [CommRing R]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R] (φ : A →+* R), (p : A) ≠ 0 →
    Function.Surjective ((Ideal.Quotient.mk (Ideal.span {(p : R)})).comp φ) →
    RingHom.ker ((Ideal.Quotient.mk (Ideal.span {(p : R)})).comp φ) = Ideal.span {(p : A)} →
    ∀ π : ℕ → A, π 0 = p → (∀ n, π (n + 1) ^ p = π n) → (∀ (n : ℕ) (x : A), (p : A) ∣ x ^ (p ^ n) → π n ∣ x) →
    ∃ pflat : PreTilt R p, PreTilt.untilt pflat = (p : R) ∧ ∀ c : PreTilt R p, PreTilt.coeff 0 c = 0 → pflat ∣ c := by
  intro p hp A R _ _ _ _ _ φ hp0 hsurj hker π hπ0 hπ hdiv
  classical
  have hpp : p.Prime := hp.out
  have : CharP (R ⧸ Ideal.span {(p : R)}) p := (inferInstance : CharP (ModP R p) p)
  set g := (Ideal.Quotient.mk (Ideal.span {(p : R)})).comp φ with hg
  have hf : ∀ n, φ (π (n + 1)) ^ p = φ (π n) := fun n => by rw [← map_pow, hπ]
  refine ⟨ReciprocityTheory.PGsh.ofRoots (fun n => φ (π n)) hf, ?_, ?_⟩
  · rw [ReciprocityTheory.PGsh.untilt_ofRoots, hπ0, map_natCast]
  intro c hc
  have hz : ∀ x, g x = 0 ↔ (p : A) ∣ x := fun x => by
    rw [← RingHom.mem_ker, hker, Ideal.mem_span_singleton]
  have hππ : ∀ n, π n ^ p ^ n = p := by
    intro n
    induction n with
    | zero => simp [hπ0]
    | succ n ih => rw [pow_succ', pow_mul, hπ, ih]
  have hcs : ∀ n, Perfection.coeff (ModP R p) p (n + 1) c ^ p = Perfection.coeff (ModP R p) p n c :=
    fun n => Perfection.coeff_pow_p' c n
  have hc0 : Perfection.coeff (ModP R p) p 0 c = 0 := by rw [← PreTilt.coeff_def]; exact hc
  have hcp : ∀ n, Perfection.coeff (ModP R p) p n c ^ p ^ n = 0 := by
    intro n
    induction n with
    | zero => simpa using hc0
    | succ n ih => rw [pow_succ', pow_mul, hcs, ih]
  choose y hy using fun n => hsurj (show R ⧸ Ideal.span {(p : R)} from Perfection.coeff (ModP R p) p n c)
  have hyp : ∀ n, (p : A) ∣ y n ^ p ^ n := fun n => (hz _).1 (by rw [map_pow, hy]; exact hcp n)
  choose z hzy using fun n => hdiv n (y n) (hyp n)
  have compat : ∀ n, g (z (n + 2) ^ p) ^ p = g (z (n + 1) ^ p) := by
    intro n
    set b := z (n + 2) ^ p - z (n + 1) with hb
    have h1 : π (n + 1) * b = y (n + 2) ^ p - y (n + 1) := by
      rw [hzy (n + 2), hzy (n + 1), mul_pow, hπ (n + 1), hb]; ring
    have h2 : g (π (n + 1) * b) = 0 := by
      rw [h1, map_sub, map_pow, hy, hy]
      exact sub_eq_zero.2 (hcs (n + 1))
    obtain ⟨w, hw⟩ := (hz _).1 h2
    have e1 : π n * b ^ p = (p : A) ^ p * w ^ p := by rw [← hπ n, ← mul_pow, hw, mul_pow]
    have hp2 : (p : A) ^ p = (p : A) ^ (p - 2) * (p : A) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hpp.two_le]
    have hn1 : π n ^ p ^ n = π n ^ (p ^ n - 1) * π n := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hpp.pos)]
    have e2 : (p : A) * b ^ p = (p : A) * ((p : A) * ((p : A) ^ (p - 2) * w ^ p * π n ^ (p ^ n - 1))) := by
      calc (p : A) * b ^ p = π n ^ p ^ n * b ^ p := by rw [hππ]
        _ = π n ^ (p ^ n - 1) * (π n * b ^ p) := by rw [hn1]; ring
        _ = _ := by rw [e1, hp2]; ring
    have hbp : g (b ^ p) = 0 := (hz _).2 ⟨_, mul_left_cancel₀ hp0 e2⟩
    have hz2 : z (n + 2) ^ p = z (n + 1) + b := by rw [hb]; ring
    rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hz2, map_pow, map_add, add_pow_char, ← map_pow g b, hbp,
      add_zero, map_pow]
  let d : PreTilt R p := ⟨fun n => g (z (n + 1) ^ p), fun n => compat n⟩
  refine ⟨d, Perfection.ext fun n => ?_⟩
  show Perfection.coeff (ModP R p) p n c = g (π n) * g (z (n + 1) ^ p)
  rw [← map_mul, ← hπ n, ← mul_pow, ← hzy (n + 1), map_pow, hy, hcs]
end GlobalTheory
