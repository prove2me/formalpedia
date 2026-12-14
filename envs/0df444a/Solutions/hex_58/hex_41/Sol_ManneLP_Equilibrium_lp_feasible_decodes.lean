-- Prove2me | solution 1 for ManneLP.Equilibrium.lp_feasible_decodes
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:36.877164+00:00
-- url     : https://prove2.me/submissions/c1b8f121-5877-4f69-b8cd-e616f5c51c0a

import Mathlib
import Definitions.hex_6d.hex_d5.Def_ManneLP_Equilibrium_Model
import Definitions.hex_b6.hex_f9.Def_ManneLP_Equilibrium_Chain
import Definitions.hex_91.hex_af.Def_ManneLP_Equilibrium_LP

open ManneLP.Equilibrium

private lemma admissible_iff (M : Model) (a : ℕ × ℕ) :
    a ∈ M.A ↔ a.1 ∈ states M ∧ a.2 ∈ actions M a.1 := by
  constructor
  · intro ha
    have h := M.A_le a ha
    exact ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha⟩⟩
  · exact fun h => (Finset.mem_filter.mp h.2).2

private lemma term_total (M : Model) (k : ℕ) (hk : k ≤ M.T) :
    ∑ t ∈ states M, termProb M k t = 1 := by
  have hs : ∀ t ∈ states M, Summable (fun n : ℕ => if k - n = t then M.p n else 0) := by
    intro t _
    refine Summable.of_nonneg_of_le ?_ ?_ M.p_hasSum.summable
    · intro n
      split
      exacts [M.p_nonneg n, le_rfl]
    · intro n
      split
      exacts [le_rfl, M.p_nonneg n]
  unfold termProb
  rw [← Summable.tsum_finsetSum hs]
  refine Eq.trans (tsum_congr ?_) M.p_hasSum.tsum_eq
  intro n
  have hmem : k - n ∈ states M := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem (k - n) hmem, if_pos rfl]
  intro t _ ht
  exact if_neg (Ne.symm ht)

private lemma all_balances (M : Model) (x : ℕ × ℕ → ℝ) (hx : IsLPFeasible M x)
    (hm : ∑ i ∈ states M, marginal M x i = 1) (t : ℕ) (ht : t ≤ M.T) :
    marginal M x t = ∑ a ∈ M.A, x a * termProb M (a.1 + a.2) t := by
  let z := fun s => ∑ a ∈ M.A, x a * termProb M (a.1 + a.2) s
  have hpos (s : ℕ) (hs : 1 ≤ s) (hsT : s ≤ M.T) : marginal M x s = z s := by
    calc
      marginal M x s = rhsPos M x s := hx.2.2 s hs hsT
      _ = z s := by
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [mul_comm (x a), termProb, ← tsum_mul_right]
        refine tsum_congr ?_
        intro n
        have he : a.1 + a.2 - n = s ↔ (a.1 : ℤ) + a.2 - n = (s : ℤ) := by omega
        simp only [ite_mul, zero_mul, he]
  by_cases h : t = 0
  · subst t
    have hz : ∑ s ∈ states M, z s = 1 := by
      unfold z
      rw [Finset.sum_comm, ← hx.2.1]
      refine Finset.sum_congr rfl ?_
      intro a ha
      rw [← Finset.mul_sum, term_total M _ (M.A_le a ha), mul_one]
    have hdiff : ∑ s ∈ states M, (marginal M x s - z s) = marginal M x 0 - z 0 := by
      refine Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)) ?_
      intro s hs hne
      have hlt := Finset.mem_range.mp hs
      exact sub_eq_zero.mpr (hpos s (by omega) (by omega))
    rw [Finset.sum_sub_distrib, hm, hz, sub_self] at hdiff
    exact sub_eq_zero.mp hdiff.symm
  · exact hpos t (by omega) ht

theorem solution (M : Model) (x : ℕ × ℕ → ℝ) (hx : IsLPFeasible M x) :
    IsRule M (decodeRule M x) ∧ IsEquilibrium M (decodeRule M x) (decodeDist M x) ∧
      ∀ a ∈ M.A, x a = jointLaw (decodeDist M x) (decodeRule M x) a := by
  have hrow (i : ℕ) (j : ℕ) (hj : j ∈ actions M i) : 0 ≤ x (i, j) :=
    hx.1 _ (Finset.mem_filter.mp hj).2
  have hnonneg (i : ℕ) : 0 ≤ marginal M x i := Finset.sum_nonneg (hrow i)
  have hmass : ∑ i ∈ states M, marginal M x i = 1 :=
    (Finset.sum_finset_product M.A (states M) (actions M) (admissible_iff M)
      (f := x)).symm.trans hx.2.1
  have hjoint : ∀ a ∈ M.A, x a = jointLaw (decodeDist M x) (decodeRule M x) a := by
    rintro ⟨i, j⟩ ha
    change x (i, j) = marginal M x i * decodeRule M x i j
    by_cases h : marginal M x i = 0
    · have hj : j ∈ actions M i := ((admissible_iff M (i, j)).mp ha).2
      rw [h, zero_mul]
      exact le_antisymm ((Finset.single_le_sum (hrow i) hj).trans_eq h) (hrow i j hj)
    · rw [decodeRule, if_pos ha, if_pos h, mul_div_cancel₀ _ h]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨fun i _ => hnonneg i, hmass, ?_⟩, hjoint⟩
  · intro i j
    unfold decodeRule
    split
    · rename_i ha
      split
      · exact div_nonneg (hx.1 _ ha) (hnonneg i)
      · split <;> simp
    · exact le_rfl
  · intro i j ha
    exact if_neg ha
  · intro i hi
    have hzero : 0 ∈ actions M i := ((admissible_iff M (i, 0)).mp (M.zero_mem i hi)).2
    by_cases h : marginal M x i = 0
    · rw [Finset.sum_eq_single_of_mem 0 hzero]
      · simp [decodeRule, M.zero_mem i hi, h]
      · intro j hj hj0
        simp [decodeRule, h, hj0]
    · calc
        _ = ∑ j ∈ actions M i, x (i, j) / marginal M x i := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [decodeRule, if_pos (Finset.mem_filter.mp hj).2, if_pos h]
        _ = 1 := by rw [← Finset.sum_div]; exact div_self h
  · intro t ht
    calc
      decodeDist M x t = ∑ a ∈ M.A, x a * termProb M (a.1 + a.2) t :=
        all_balances M x hx hmass t ht
      _ = _ := by
        rw [Finset.sum_finset_product M.A (states M) (actions M) (admissible_iff M)]
        refine Finset.sum_congr rfl ?_
        intro i _
        unfold ManneLP.Equilibrium.trans
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j hj
        rw [hjoint (i, j) (Finset.mem_filter.mp hj).2, jointLaw, mul_assoc]
