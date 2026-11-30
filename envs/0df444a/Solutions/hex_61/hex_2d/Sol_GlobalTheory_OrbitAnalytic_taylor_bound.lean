-- Prove2me | solution 1 for GlobalTheory.OrbitAnalytic.taylor_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:37:41.110461+00:00
-- url     : https://prove2.me/submissions/20090572-8dca-4f22-902b-31a735088926

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_53.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnalyticOnNhdOrbitOfDerivSeqNormEq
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


section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open Filter Topology
namespace GlobalTheory.OrbitAnalytic
private lemma hasDerivAt_sum_pow_div_factorial_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℕ → E) (N : ℕ) (s : ℝ) :
    HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range (N + 1), (x ^ k / (k.factorial : ℝ)) • c k)
      (∑ k ∈ Finset.range N, (s ^ k / (k.factorial : ℝ)) • c (k + 1)) s := by
  induction N with
  | zero => simpa using hasDerivAt_const s (c 0)
  | succ n ih =>
    have hterm : HasDerivAt (fun x : ℝ => (x ^ (n + 1) / ((n + 1).factorial : ℝ)) • c (n + 1))
        ((s ^ n / (n.factorial : ℝ)) • c (n + 1)) s := by
      have h := ((hasDerivAt_pow (n + 1) s).div_const ((n + 1).factorial : ℝ)).smul_const (c (n + 1))
      convert h using 2
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
    have e : (fun x : ℝ => ∑ k ∈ Finset.range (n + 1 + 1), (x ^ k / (k.factorial : ℝ)) • c k) =
        fun x => (∑ k ∈ Finset.range (n + 1), (x ^ k / (k.factorial : ℝ)) • c k) +
          (x ^ (n + 1) / ((n + 1).factorial : ℝ)) • c (n + 1) := by
      funext x
      exact Finset.sum_range_succ _ _
    rw [e]
    exact (ih.add hterm).congr_deriv (Finset.sum_range_succ _ _).symm
private lemma norm_sub_taylor_sum_le_of_hasDerivAt_tower {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (M a : ℝ)
    (N : ℕ) : ∀ (f : ℕ → ℝ → E), (∀ k t, HasDerivAt (f k) (f (k + 1) t) t) →
      (∀ t, ‖f N t‖ ≤ M) → ∀ z : ℝ, 0 ≤ z →
      ‖f 0 (a + z) - ∑ k ∈ Finset.range N, (z ^ k / (k.factorial : ℝ)) • f k a‖
        ≤ z ^ N / (N.factorial : ℝ) * M := by
  induction N with
  | zero =>
    intro f _ hM z _
    simpa using hM (a + z)
  | succ n ih =>
    intro f hf hM z hz
    have hder : ∀ s, HasDerivAt
        (fun s : ℝ => f 0 (a + s) - ∑ k ∈ Finset.range (n + 1), (s ^ k / (k.factorial : ℝ)) • f k a)
        (f 1 (a + s) - ∑ k ∈ Finset.range n, (s ^ k / (k.factorial : ℝ)) • f (k + 1) a) s := by
      intro s
      exact ((hf 0 (a + s)).comp_const_add a s).sub (hasDerivAt_sum_pow_div_factorial_smul (fun k => f k a) n s)
    have hB : ∀ s, HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n + 1).factorial : ℝ) * M)
        (s ^ n / (n.factorial : ℝ) * M) s := by
      intro s
      refine (((hasDerivAt_pow (n + 1) s).div_const ((n + 1).factorial : ℝ)).mul_const M).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
    have ha0 : ‖(fun s : ℝ => f 0 (a + s) -
          ∑ k ∈ Finset.range (n + 1), (s ^ k / (k.factorial : ℝ)) • f k a) 0‖ ≤
        (fun x : ℝ => x ^ (n + 1) / ((n + 1).factorial : ℝ) * M) 0 := by
      simp [Finset.sum_range_succ']
    have hbound : ∀ s ∈ Set.Ico (0 : ℝ) z,
        ‖f 1 (a + s) - ∑ k ∈ Finset.range n, (s ^ k / (k.factorial : ℝ)) • f (k + 1) a‖ ≤
          s ^ n / (n.factorial : ℝ) * M := fun s hs =>
      ih (fun k => f (k + 1)) (fun k t => hf (k + 1) t) hM s hs.1
    have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun s _ => (hder s).continuousAt.continuousWithinAt)
      (fun s _ => (hder s).hasDerivWithinAt) ha0 hB hbound
    exact key ⟨hz, le_rfl⟩
end GlobalTheory.OrbitAnalytic
end

set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open Filter Topology
open GlobalTheory GlobalTheory.OrbitAnalytic
namespace GlobalTheory.OrbitAnalytic
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → ℝ → E) (hf : ∀ k t, HasDerivAt (f k) (f (k + 1) t) t) (a z : ℝ) (N : ℕ) (M : ℝ)
    (hM : ∀ t, ‖f (N + 1) t‖ ≤ M) :
    ‖f 0 (a + z) - ∑ k ∈ Finset.range (N + 1), (z ^ k / (k.factorial : ℝ)) • f k a‖
      ≤ |z| ^ (N + 1) / (N.factorial : ℝ) * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hfac : (0 : ℝ) < N.factorial := by positivity
  have hfac' : (N.factorial : ℝ) ≤ (N + 1).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ N)
  rcases le_or_gt 0 z with hz | hz
  · have h := norm_sub_taylor_sum_le_of_hasDerivAt_tower M a (N + 1) f hf hM z hz
    rw [abs_of_nonneg hz]
    exact h.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (pow_nonneg hz _) hfac hfac') hM0)
  · obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ → E, ∀ k t, g k t = ((-1 : ℝ) ^ k) • f k (-t) :=
      ⟨fun k t => ((-1 : ℝ) ^ k) • f k (-t), fun _ _ => rfl⟩
    have hgd : ∀ k t, HasDerivAt (g k) (g (k + 1) t) t := by
      intro k t
      have h1 := (hf k (0 - t)).comp_const_sub 0 t
      simp only [zero_sub] at h1
      have h2 := h1.const_smul ((-1 : ℝ) ^ k)
      have hgk : g k = fun x => ((-1 : ℝ) ^ k) • f k (-x) := funext (hg k)
      rw [hgk, hg]
      exact h2.congr_deriv (by rw [pow_succ, mul_smul, neg_one_smul])
    have hgM : ∀ t, ‖g (N + 1) t‖ ≤ M := by
      intro t
      simpa [hg, norm_smul] using hM (-t)
    have h := norm_sub_taylor_sum_le_of_hasDerivAt_tower M (-a) (N + 1) g hgd hgM (-z) (by linarith)
    have e1 : g 0 (-a + -z) = f 0 (a + z) := by
      rw [hg]
      simp only [pow_zero, one_smul, neg_add, neg_neg]
    have e2 : ∑ k ∈ Finset.range (N + 1), ((-z) ^ k / (k.factorial : ℝ)) • g k (-a) =
        ∑ k ∈ Finset.range (N + 1), (z ^ k / (k.factorial : ℝ)) • f k a := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hg, neg_neg, smul_smul]
      congr 1
      rw [neg_pow]
      have h1 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by
        rw [← mul_pow]
        norm_num
      calc (-1) ^ k * z ^ k / (k.factorial : ℝ) * (-1) ^ k
          = ((-1) ^ k * (-1) ^ k) * (z ^ k / (k.factorial : ℝ)) := by ring
        _ = z ^ k / (k.factorial : ℝ) := by rw [h1, one_mul]
    rw [e1, e2] at h
    rw [abs_of_neg hz]
    exact h.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (pow_nonneg (by linarith) _) hfac hfac') hM0)
end GlobalTheory.OrbitAnalytic
