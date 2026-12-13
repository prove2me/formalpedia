-- Prove2me | solution 1 for ElliottHalberstam.sum_card_classes_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:08:55.117886+00:00
-- url     : https://prove2.me/submissions/8dd02cc8-fb53-499f-9977-9ffed353917c

import Mathlib

section
open Finset

namespace ElliottHalberstam

theorem natCast_le_add_pairs (c : ℕ) {T : ℝ} (hT : 0 < T) :
    (c : ℝ) ≤ T + 1 + ((c * c - c : ℕ) : ℝ) / T := by
  have hnn : (0 : ℝ) ≤ ((c * c - c : ℕ) : ℝ) / T := by positivity
  rcases le_or_gt (c : ℝ) (T + 1) with h | h
  · linarith
  · have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | h0
      · norm_num at h; linarith
      · exact h0
    have e : ((c * c - c : ℕ) : ℝ) = c * ((c : ℝ) - 1) := by
      have : c * c - c = c * (c - 1) := by rw [Nat.mul_sub, mul_one]
      rw [this]; push_cast [Nat.cast_sub hc1]; ring
    rw [e]
    have : (c : ℝ) ≤ c * ((c : ℝ) - 1) / T := by
      rw [le_div_iff₀ hT]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg c)
    linarith

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
theorem solution {M : Finset ℕ} {f : ℕ → ℕ} (hf : Set.InjOn f M) (Q : ℕ)
    (a : ∀ q : ℕ, ZMod q) {T : ℝ} (hT : 0 < T) :
    ∑ q ∈ Icc 1 Q, (#{m ∈ M | ((f m : ℕ) : ZMod q) = a q} : ℝ) ≤
      Q * (T + 1) + 2 * ((∑ p ∈ M ×ˢ M, #(f p.2 - f p.1).divisors : ℕ) : ℝ) / T := by
  set c : ℕ → ℕ := fun q ↦ #{m ∈ M | ((f m : ℕ) : ZMod q) = a q} with hc
  set V : ℕ := ∑ p ∈ M ×ˢ M, #(f p.2 - f p.1).divisors with hV
  -- pairs in a class
  have hpairs : ∀ q, c q * c q - c q ≤
      #{p ∈ M.offDiag | ((f p.1 : ℕ) : ZMod q) = ((f p.2 : ℕ) : ZMod q)} := by
    intro q
    rw [hc, ← offDiag_card]
    refine card_le_card fun p hp ↦ ?_
    rw [mem_offDiag] at hp
    obtain ⟨h1, h2, hne⟩ := hp
    rw [mem_filter] at h1 h2
    exact mem_filter.2 ⟨mem_offDiag.2 ⟨h1.1, h2.1, hne⟩, h1.2.trans h2.2.symm⟩
  -- double counting
  have hdc : ∑ q ∈ Icc 1 Q, #{p ∈ M.offDiag | ((f p.1 : ℕ) : ZMod q) = ((f p.2 : ℕ) : ZMod q)}
      ≤ 2 * V := by
    calc ∑ q ∈ Icc 1 Q, #{p ∈ M.offDiag | ((f p.1 : ℕ) : ZMod q) = ((f p.2 : ℕ) : ZMod q)}
        = ∑ p ∈ M.offDiag, #{q ∈ Icc 1 Q | ((f p.1 : ℕ) : ZMod q) = ((f p.2 : ℕ) : ZMod q)} :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ ≤ ∑ p ∈ M.offDiag, (#(f p.2 - f p.1).divisors + #(f p.1 - f p.2).divisors) := by
          refine sum_le_sum fun p hp ↦ ?_
          rw [mem_offDiag] at hp
          have hne : f p.1 ≠ f p.2 := fun h ↦ hp.2.2 (hf hp.1 hp.2.1 h)
          refine (card_le_card fun q hq ↦ ?_).trans (card_union_le _ _)
          rw [mem_filter, ZMod.natCast_eq_natCast_iff] at hq
          rw [mem_union, Nat.mem_divisors, Nat.mem_divisors]
          rcases lt_or_gt_of_ne hne with h | h
          · exact Or.inl ⟨(Nat.modEq_iff_dvd' h.le).1 hq.2, by omega⟩
          · exact Or.inr ⟨(Nat.modEq_iff_dvd' h.le).1 hq.2.symm, by omega⟩
      _ ≤ ∑ p ∈ M ×ˢ M, (#(f p.2 - f p.1).divisors + #(f p.1 - f p.2).divisors) :=
          sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
            rw [mem_offDiag] at hp; exact mem_product.2 ⟨hp.1, hp.2.1⟩) fun _ _ _ ↦ Nat.zero_le _
      _ = 2 * V := by
          rw [sum_add_distrib, two_mul, hV]
          congr 1
          rw [sum_product, sum_product, sum_comm]
  have hsum : ∑ q ∈ Icc 1 Q, (c q * c q - c q) ≤ 2 * V :=
    (sum_le_sum fun q _ ↦ hpairs q).trans hdc
  calc ∑ q ∈ Icc 1 Q, (c q : ℝ)
      ≤ ∑ q ∈ Icc 1 Q, (T + 1 + ((c q * c q - c q : ℕ) : ℝ) / T) :=
        sum_le_sum fun q _ ↦ natCast_le_add_pairs (c q) hT
    _ = Q * (T + 1) + ((∑ q ∈ Icc 1 Q, (c q * c q - c q) : ℕ) : ℝ) / T := by
        rw [sum_add_distrib, sum_const, Nat.card_Icc, ← sum_div]
        push_cast
        simp
        ring
    _ ≤ Q * (T + 1) + 2 * (V : ℝ) / T := by
        gcongr
        exact_mod_cast hsum
