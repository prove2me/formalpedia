-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Guide.guide_entry_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:33:24.788657+00:00
-- url     : https://prove2.me/submissions/bec28c60-be5b-4e1a-911a-169abc29e63f

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
/-- Disjoint charges, each heavier than τ, inside a set of total weight F: their number is ≤ F/τ. -/
theorem cct_charge_count {ι E : Type} [DecidableEq E] (arcs : Finset E) (c : E → ℝ)
    (hc : ∀ e ∈ arcs, 0 ≤ c e) (τ : ℝ) (I : Finset ι) (S : ι → Finset E)
    (hS : ∀ i ∈ I, S i ⊆ arcs) (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j))
    (hτ : ∀ i ∈ I, τ < (S i).sum c) : (I.card : ℝ) * τ ≤ arcs.sum c := by
  have h1 : (I.card : ℝ) * τ ≤ I.sum fun i => (S i).sum c := by
    have := sum_le_sum fun i hi => (hτ i hi).le
    rw [sum_const, nsmul_eq_mul] at this
    exact this
  have h2 : (I.sum fun i => (S i).sum c) = (I.biUnion S).sum c := by
    rw [sum_biUnion]
    intro i hi j hj hij; exact hdisj i hi j hj hij
  have h3 : (I.biUnion S).sum c ≤ arcs.sum c :=
    sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr hS) fun e he _ => hc e he
  linarith

open Finset in
theorem solution {ι E : Type} [DecidableEq ι] [DecidableEq E] (arcs : Finset E) (c : E → ℝ)
    (hc : ∀ e ∈ arcs, 0 ≤ c e) (τ : ℝ) (hτ0 : 0 < τ)
    (whole : Finset ι) (S : ι → Finset E) (hS : ∀ i ∈ whole, S i ⊆ arcs)
    (hSd : ∀ i ∈ whole, ∀ j ∈ whole, i ≠ j → Disjoint (S i) (S j))
    (hSτ : ∀ i ∈ whole, τ < (S i).sum c)
    (mixed : Finset ι) (K : ℕ) (cls : ι → ℕ) (hcls : ∀ i ∈ mixed, cls i < K)
    (T : ι → Finset E) (hT : ∀ i ∈ mixed, T i ⊆ arcs)
    (hTd : ∀ i ∈ mixed, ∀ j ∈ mixed, i ≠ j → cls i = cls j → Disjoint (T i) (T j))
    (hTτ : ∀ i ∈ mixed, τ < (T i).sum c) :
    ((whole ∪ mixed).card : ℝ) ≤ (1 + K) * arcs.sum c / τ := by
  have hw := cct_charge_count arcs c hc τ whole S hS hSd hSτ
  have hm : (mixed.card : ℝ) * τ ≤ K * arcs.sum c := by
    have hsplit : mixed.card = (range K).sum fun k => (mixed.filter fun i => cls i = k).card := by
      rw [card_eq_sum_card_fiberwise (f := cls) (t := range K) (fun i hi => mem_range.mpr (hcls i hi))]
    have hk : ∀ k ∈ range K, ((mixed.filter fun i => cls i = k).card : ℝ) * τ ≤ arcs.sum c := by
      intro k _
      apply cct_charge_count arcs c hc τ _ T
      · intro i hi; exact hT i (mem_filter.mp hi).1
      · intro i hi j hj hij
        exact hTd i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij
          ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      · intro i hi; exact hTτ i (mem_filter.mp hi).1
    rw [hsplit]; push_cast
    rw [sum_mul]
    calc (range K).sum (fun k => ((mixed.filter fun i => cls i = k).card : ℝ) * τ)
        ≤ (range K).sum (fun _ => arcs.sum c) := sum_le_sum hk
      _ = K * arcs.sum c := by simp
  have hu : ((whole ∪ mixed).card : ℝ) ≤ whole.card + mixed.card := by
    exact_mod_cast card_union_le whole mixed
  rw [le_div_iff₀ hτ0]
  nlinarith
