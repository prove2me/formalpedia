-- Prove2me | solution 1 for MixedPB.greedy_efficient_up_to_one_among_outcomes_containing_preselection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:22:00.93908+00:00
-- url     : https://prove2.me/submissions/dc98d790-4874-4d56-9d68-90b054737903

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

open MixedPB

namespace GreedyEffP0

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma welfare_eq (I : Instance n P) (S : Finset P) :
    welfare I S = ∑ q ∈ S, I.cost q * (supporters I q).card := by
  unfold welfare costSatisfaction costSet
  have : ∀ i, ∑ q ∈ S ∩ I.approvals i, I.cost q
      = ∑ q ∈ S, if i ∈ supporters I q then I.cost q else 0 := by
    intro i
    rw [← Finset.sum_filter]
    congr 1; ext q; simp [supporters, Finset.mem_inter]
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
    Finset.univ_inter]; ring

lemma run_mono (I : Instance n P) (B : ℝ) (v : GreedyVariant) (S T : Finset P)
    (h : GreedyRun I B v S T) : S ⊆ T := by
  induction h with
  | stop _ _ => exact le_rfl
  | stop_early _ _ _ _ _ => exact le_rfl
  | step_standard S T p _ _ _ ih => exact (Finset.subset_insert p S).trans ih
  | step_early S T p _ _ _ _ ih => exact (Finset.subset_insert p S).trans ih

/-- Run invariant: unless everything is selected, there is a maximum-support unselected
project `p` and an intermediate state `M` of the run at which `p` no longer fits, such that
every project added before `M` has support at least `|N_p|`. -/
lemma claim (I : Instance n P) (B : ℝ) (v : GreedyVariant) (S T : Finset P)
    (h : GreedyRun I B v S T) :
    T = Finset.univ ∨ ∃ p, p ∉ T ∧
      (∀ q, q ∉ T → (supporters I q).card ≤ (supporters I p).card) ∧
      ∃ M, S ⊆ M ∧ M ⊆ T ∧
        (∀ q ∈ M, q ∉ S → (supporters I p).card ≤ (supporters I q).card) ∧
        B < costSet I M + I.cost p := by
  induction h with
  | stop S hstop =>
      by_cases hU : S = Finset.univ
      · exact Or.inl hU
      · right
        have hne : (Finset.univ \ S).Nonempty := by
          rw [Finset.sdiff_nonempty]
          intro hsub
          exact hU (Finset.eq_univ_of_forall fun x => hsub (Finset.mem_univ x))
        obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image (Finset.univ \ S)
          (fun q => (supporters I q).card) hne
        have hpS : p ∉ S := (Finset.mem_sdiff.1 hp).2
        refine ⟨p, hpS, fun q hq => hpmax q (by simp [hq]), S, le_rfl, le_rfl,
          fun q hq hqS => absurd hq hqS, hstop p hpS⟩
  | stop_early S p0 _ hmax hunaff =>
      right
      exact ⟨p0, hmax.1, hmax.2, S, le_rfl, le_rfl, fun q hq hqS => absurd hq hqS, hunaff⟩
  | step_standard S T x _ hmax hrest ih =>
      rcases ih with hU | ⟨p, hpT, hpmax, M, hxSM, hMT, hMsup, hcost⟩
      · exact Or.inl hU
      · right
        have hST := run_mono I B _ _ _ hrest
        have hpS : p ∉ S := fun h => hpT (hST (Finset.mem_insert_of_mem h))
        refine ⟨p, hpT, hpmax, ?_⟩
        by_cases haff : costSet I S + I.cost p ≤ B
        · have hpx : (supporters I p).card ≤ (supporters I x).card := hmax.2 p ⟨hpS, haff⟩
          refine ⟨M, (Finset.subset_insert x S).trans hxSM, hMT, fun q hq hqS => ?_, hcost⟩
          by_cases hqx : q = x
          · rw [hqx]; exact hpx
          · exact hMsup q hq (by simp [hqx, hqS])
        · push Not at haff
          exact ⟨S, le_rfl, (Finset.subset_insert x S).trans hST,
            fun q hq hqS => absurd hq hqS, haff⟩
  | step_early S T x _ hmax _ hrest ih =>
      rcases ih with hU | ⟨p, hpT, hpmax, M, hxSM, hMT, hMsup, hcost⟩
      · exact Or.inl hU
      · right
        have hST := run_mono I B _ _ _ hrest
        have hpS : p ∉ S := fun h => hpT (hST (Finset.mem_insert_of_mem h))
        have hpx : (supporters I p).card ≤ (supporters I x).card := hmax.2 p hpS
        refine ⟨p, hpT, hpmax, M, (Finset.subset_insert x S).trans hxSM, hMT,
          fun q hq hqS => ?_, hcost⟩
        by_cases hqx : q = x
        · rw [hqx]; exact hpx
        · exact hMsup q hq (by simp [hqx, hqS])

end GreedyEffP0

open GreedyEffP0 in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (P₀ Q : Finset P)
    (hQ : IsGreedyOutcome I v B_G P₀ Q) :
    (∀ S, P₀ ⊆ S → FeasibleAt I B_G S → welfare I S ≤ welfare I Q) ∨
      ∃ p, p ∉ Q ∧ ∀ S, P₀ ⊆ S → FeasibleAt I B_G S →
        welfare I S ≤ welfare I (insert p Q) := by
  unfold IsGreedyOutcome at hQ
  set w : P → ℝ := fun q => I.cost q * (supporters I q).card with hw
  have hwnn : ∀ q, 0 ≤ w q := fun q => mul_nonneg (I.cost_pos q).le (Nat.cast_nonneg _)
  rcases claim I B_G v P₀ Q hQ with hU | ⟨p, hpQ, hpmax, M, hP₀M, hMQ, hMsup, hcost⟩
  · left
    intro S _ _
    rw [welfare_eq, welfare_eq, hU]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun q _ _ => hwnn q)
  · right
    refine ⟨p, hpQ, fun S hP₀S hSf => ?_⟩
    set d : ℝ := ((supporters I p).card : ℝ) with hd
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    rw [welfare_eq, welfare_eq, Finset.sum_insert hpQ]
    change ∑ q ∈ S, w q ≤ w p + ∑ q ∈ Q, w q
    rw [← Finset.sum_inter_add_sum_sdiff S Q w, ← Finset.sum_inter_add_sum_sdiff Q S w,
      Finset.inter_comm Q S]
    -- bound on the part of `S` outside `Q`
    have hX : ∑ q ∈ S \ Q, w q ≤ d * costSet I (S \ Q) := by
      unfold costSet
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have hqQ : q ∉ Q := (Finset.mem_sdiff.1 hq).2
      have : ((supporters I q).card : ℝ) ≤ d := by rw [hd]; exact_mod_cast hpmax q hqQ
      simp only [hw]
      nlinarith [I.cost_pos q]
    -- bound on the part of `Q` outside `S`
    have hY : d * costSet I (M \ S) ≤ ∑ q ∈ Q \ S, w q := by
      calc d * costSet I (M \ S) = ∑ q ∈ M \ S, d * I.cost q := by
            unfold costSet; rw [Finset.mul_sum]
        _ ≤ ∑ q ∈ M \ S, w q := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqS : q ∉ S := (Finset.mem_sdiff.1 hq).2
            have hqP₀ : q ∉ P₀ := fun h => hqS (hP₀S h)
            have : d ≤ ((supporters I q).card : ℝ) := by
              rw [hd]; exact_mod_cast hMsup q (Finset.mem_sdiff.1 hq).1 hqP₀
            simp only [hw]
            nlinarith [I.cost_pos q]
        _ ≤ ∑ q ∈ Q \ S, w q :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff hMQ le_rfl)
              (fun q _ _ => hwnn q)
    -- cost comparison
    have hc1 : costSet I (S ∩ Q) + costSet I (S \ Q) = costSet I S := by
      unfold costSet; exact Finset.sum_inter_add_sum_sdiff S Q _
    have hc2 : costSet I (M ∩ S) + costSet I (M \ S) = costSet I M := by
      unfold costSet; exact Finset.sum_inter_add_sum_sdiff M S _
    have hc3 : costSet I (M ∩ S) ≤ costSet I (S ∩ Q) := by
      unfold costSet
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => (I.cost_pos q).le)
      intro q hq
      rw [Finset.mem_inter] at hq ⊢
      exact ⟨hq.2, hMQ hq.1⟩
    have hSf' : costSet I S ≤ B_G := hSf
    have hc : costSet I (S \ Q) ≤ costSet I (M \ S) + I.cost p := by linarith
    have hwp : w p = I.cost p * d := rfl
    have := mul_le_mul_of_nonneg_left hc hd0
    nlinarith
