-- Prove2me | solution 1 for GlobalTheory.GaussExt.exists_ext_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:04:29.766369+00:00
-- url     : https://prove2.me/submissions/ea86f587-261e-4919-80fd-9a9bf850c3aa

import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_8f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorGaussNormUltrametricStatement
import Definitions.hex_05.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorGaussNormMulStatement
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltNormUltrametricEqZeroStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_3b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormExtensionAcris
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
noncomputable section
open GlobalTheory GlobalTheory.GaussExt
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc Filter Topology
open scoped Formalism.Per
namespace GlobalTheory.GaussExt
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (p : ℕ) (N : A → ℝ)
    (h0 : ∀ x, 0 ≤ N x ∧ N x ≤ 1)
    (hadd : ∀ x y, N (x + y) ≤ max (N x) (N y)) (hneg : ∀ x, N (-x) = N x)
    (hmul : ∀ x y, N (x * y) = N x * N y) (hp : N p < 1)
    (hd : ∀ (x : B) (k : ℕ), ∃ (s : A) (z : B), x = f s + (p : B) ^ k * z)
    (hr : ∀ (s : A) (k : ℕ), (p : B) ^ k ∣ f s → (p : A) ^ k ∣ s) :
    ∃ N' : B → ℝ, (∀ x, 0 ≤ N' x ∧ N' x ≤ 1) ∧ (∀ x y, N' (x + y) ≤ max (N' x) (N' y)) ∧
      (∀ x, N' (-x) = N' x) ∧ (∀ x y, N' (x * y) = N' x * N' y) ∧ ∀ a, N' (f a) = N a := by
  have hpow : ∀ (k : ℕ) (z : A), N ((p : A) ^ k * z) ≤ N p ^ k := by
    intro k
    induction k with
    | zero => intro z; simpa using (h0 z).2
    | succ k ih =>
      intro z
      rw [pow_succ', mul_assoc, hmul, pow_succ']
      exact mul_le_mul_of_nonneg_left (ih z) (h0 _).1
  have hle : ∀ (k : ℕ) (s t : A), (p : B) ^ k ∣ f s - f t → N s ≤ N t + N p ^ k := by
    intro k s t h
    rw [← map_sub] at h
    obtain ⟨z, hz⟩ := hr _ _ h
    have h1 : s = t + (p : A) ^ k * z := by rw [← hz]; ring
    have h2 := hadd t ((p : A) ^ k * z)
    rw [← h1] at h2
    have h3 := hpow k z
    have h4 := (h0 t).1
    have h5 := pow_nonneg (h0 p).1 k
    exact h2.trans (max_le (by linarith) (by linarith))
  have hdist : ∀ (k : ℕ) (s t : A), (p : B) ^ k ∣ f s - f t → dist (N s) (N t) ≤ N p ^ k := by
    intro k s t h
    have h1 := hle k s t h
    have h2 := hle k t s (by rw [← neg_sub]; exact h.neg_right)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have hlim : Tendsto (fun k : ℕ => N p ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (h0 _).1 hp
  have hs : ∀ x : B, ∃ s : ℕ → A, ∀ k, (p : B) ^ k ∣ x - f (s k) := by
    intro x
    choose s z h using hd x
    exact ⟨s, fun k => ⟨z k, by rw [sub_eq_iff_eq_add', ← h k]⟩⟩
  have hex : ∀ x : B, ∃ t : ℝ, ∀ s : ℕ → A, (∀ k, (p : B) ^ k ∣ x - f (s k)) →
      Tendsto (fun k => N (s k)) atTop (𝓝 t) := by
    intro x
    obtain ⟨s, hs⟩ := hs x
    have hc : CauchySeq fun k => N (s k) :=
      cauchySeq_of_le_tendsto_0' (fun k => N p ^ k) (fun n m h => hdist n _ _ (by
        have := ((pow_dvd_pow _ h).trans (hs m)).sub (hs n)
        convert this using 1; ring)) hlim
    obtain ⟨t, ht⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨t, fun s' hs' => ht.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun k => hdist k _ _ ?_) hlim)⟩
    have := (hs' k).sub (hs k)
    convert this using 1; ring
  choose N' hN' using hex
  refine ⟨N', fun x => ?_, fun x y => ?_, fun x => ?_, fun x y => ?_, fun a => ?_⟩
  · obtain ⟨s, hs⟩ := hs x
    exact ⟨ge_of_tendsto' (hN' x s hs) fun k => (h0 _).1, le_of_tendsto' (hN' x s hs) fun k => (h0 _).2⟩
  · obtain ⟨s, hx⟩ := hs x
    obtain ⟨t, hy⟩ := hs y
    refine le_of_tendsto_of_tendsto' (hN' (x + y) (fun k => s k + t k) fun k => ?_)
      ((hN' x s hx).max (hN' y t hy)) fun k => hadd _ _
    have := (hx k).add (hy k)
    convert this using 1; rw [map_add]; ring
  · obtain ⟨s, hx⟩ := hs x
    refine tendsto_nhds_unique (hN' (-x) (fun k => -s k) fun k => ?_) (by simpa only [hneg] using hN' x s hx)
    have := (hx k).neg_right
    convert this using 1; rw [map_neg]; ring
  · obtain ⟨s, hx⟩ := hs x
    obtain ⟨t, hy⟩ := hs y
    refine tendsto_nhds_unique (hN' (x * y) (fun k => s k * t k) fun k => ?_)
      (by simpa only [hmul] using (hN' x s hx).mul (hN' y t hy))
    have := ((hx k).mul_right y).add ((hy k).mul_left (f (s k)))
    convert this using 1; rw [map_mul]; ring
  · exact tendsto_nhds_unique (hN' (f a) (fun _ => a) fun k => by simp) tendsto_const_nhds
end GlobalTheory.GaussExt
