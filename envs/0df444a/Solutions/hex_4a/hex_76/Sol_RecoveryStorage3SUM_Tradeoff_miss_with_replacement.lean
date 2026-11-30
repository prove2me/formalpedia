-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.miss_with_replacement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:37:14.75106+00:00
-- url     : https://prove2.me/submissions/69b326b5-f108-4625-b121-fe3d56e49006

import Mathlib

set_option autoImplicit false

theorem solution {α : Type} [DecidableEq α] (A W : Finset α) (hW : W ⊆ A) (m : ℕ)
    (hA : 0 < A.card) :
    ((Fintype.piFinset (fun _ : Fin m => A)).filter (fun f => ∀ i, f i ∉ W)).card =
        (A.card - W.card) ^ m ∧
      (((A.card - W.card : ℕ) : ℝ) / A.card) ^ m ≤ Real.exp (-(m * W.card : ℝ) / A.card) := by
  have hle : W.card ≤ A.card := Finset.card_le_card hW
  constructor
  · have : (Fintype.piFinset (fun _ : Fin m => A)).filter (fun f => ∀ i, f i ∉ W) =
        Fintype.piFinset (fun _ : Fin m => A \ W) := by
      ext f
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_sdiff]
      exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
    rw [this, Fintype.card_piFinset, Finset.card_sdiff_of_subset hW]
    simp
  · have hA' : (0 : ℝ) < A.card := by exact_mod_cast hA
    have hx : ((A.card - W.card : ℕ) : ℝ) / A.card = 1 + (-(W.card : ℝ) / A.card) := by
      rw [Nat.cast_sub hle]; field_simp; ring
    have h0 : 0 ≤ ((A.card - W.card : ℕ) : ℝ) / A.card := by positivity
    have h1 : ((A.card - W.card : ℕ) : ℝ) / A.card ≤ Real.exp (-(W.card : ℝ) / A.card) := by
      rw [hx]; linarith [Real.add_one_le_exp (-(W.card : ℝ) / A.card)]
    calc (((A.card - W.card : ℕ) : ℝ) / A.card) ^ m
        ≤ (Real.exp (-(W.card : ℝ) / A.card)) ^ m := pow_le_pow_left₀ h0 h1 m
      _ = Real.exp (-(m * W.card : ℝ) / A.card) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
