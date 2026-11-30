-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_eq_zero_of_powerSum_eq_zero_457b42b342e7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:44:47.989136+00:00
-- url     : https://prove2.me/submissions/f91c85b1-246e-4d3a-9c3b-57acae62f839

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNormLemmaX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Filter Topology Metric Set
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
namespace GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
theorem _root_.solution {α : Type*} (s : Finset α) (a : α → ℂ)
    (h : ∀ j : ℕ, 1 ≤ j → ∑ i ∈ s, a i ^ j = 0) : ∀ i ∈ s, a i = 0 := by
  classical
  intro i₀ hi₀
  by_contra hb
  set b := a i₀ with hb_def
  set T := (s.image a).erase b
  set Q : Polynomial ℂ := Polynomial.X * ∏ c ∈ T, (Polynomial.X - Polynomial.C c) with hQ_def
  have hQ : ∀ x, Q.eval x = x * ∏ c ∈ T, (x - c) := by
    intro x; simp [Q, Polynomial.eval_prod]
  have h1 : ∑ i ∈ s, Q.eval (a i) = 0 := by
    simp_rw [Polynomial.eval_eq_sum_range]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [Q]
    · rw [h k hk, mul_zero]
  have h2 : ∑ i ∈ s, Q.eval (a i) = ∑ i ∈ s, if a i = b then Q.eval b else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    split_ifs with hab
    · rw [hab]
    · rw [hQ]
      by_cases hai : a i = 0
      · simp [hai]
      · have hT : a i ∈ T := Finset.mem_erase.2 ⟨hab, Finset.mem_image_of_mem a hi⟩
        rw [Finset.prod_eq_zero hT (sub_self _), mul_zero]
  rw [h2, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at h1
  have hcard : ((s.filter fun i => a i = b).card : ℂ) ≠ 0 := by
    have hm : i₀ ∈ s.filter fun i => a i = b := Finset.mem_filter.2 ⟨hi₀, rfl⟩
    exact_mod_cast (Finset.card_pos.2 ⟨_, hm⟩).ne'
  have hQb : Q.eval b ≠ 0 := by
    rw [hQ]
    refine mul_ne_zero hb (Finset.prod_ne_zero_iff.2 fun c hc => sub_ne_zero.2 ?_)
    exact (Finset.ne_of_mem_erase hc).symm
  exact mul_ne_zero hcard hQb h1
end GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
