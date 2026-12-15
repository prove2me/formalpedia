-- Prove2me | solution 1 for QuadBogolyubov.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:32:06.97457+00:00
-- url     : https://prove2.me/submissions/9da03c57-1796-4407-9911-5d7f9cdad533

import Mathlib
import Definitions.hex_3b.hex_6d.Def_QuadBogolyubov_gowersU3

set_option autoImplicit false

open scoped BigOperators Pointwise

open QuadBogolyubov

theorem ind_sum_aux {n : ℕ} (A S : Finset (Fin n → ZMod 2)) :
    ∑ x ∈ S, (ind A x : ℝ) = ((A ∩ S).card : ℝ) := by
  classical
  have h : ∀ x, (ind A x : ℝ) = if x ∈ A then 1 else 0 := by
    intro x; unfold ind; split_ifs <;> rfl
  simp only [h]
  rw [Finset.sum_boole]
  congr 2
  ext x; simp [and_comm]

theorem solution {n : ℕ} (A W : Finset (Fin n → ZMod 2)) (q : (Fin n → ZMod 2) → ZMod 2)
    (δ γ : ℝ) (hW : W.Nonempty)
    (hdens : δ * (W.card : ℝ) ≤ ((A ∩ W).card : ℝ))
    (hcorr : γ ≤ |𝔼 x ∈ W, ((ind A x : ℝ) - δ) * (-1 : ℝ) ^ (q x).val|) :
    ∃ b : ZMod 2, (W.filter (fun x => q x = b)).Nonempty ∧
      δ + (γ / 4) * ((W.card : ℝ) / ((W.filter (fun x => q x = b)).card : ℝ)) ≤
        ((A ∩ W.filter (fun x => q x = b)).card : ℝ) /
          ((W.filter (fun x => q x = b)).card : ℝ) := by
  classical
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  -- per-class sums
  have hS : ∀ b : ZMod 2, ∑ x ∈ W.filter (fun x => q x = b), ((ind A x : ℝ) - δ)
      = ((A ∩ W.filter (fun x => q x = b)).card : ℝ) - δ * ((W.filter (fun x => q x = b)).card : ℝ) := by
    intro b
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [ind_sum_aux]
  have hsplit : ∀ f : (Fin n → ZMod 2) → ℝ, ∑ x ∈ W, f x
      = ∑ x ∈ W.filter (fun x => q x = 0), f x + ∑ x ∈ W.filter (fun x => q x = 1), f x := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not W (fun x => q x = 0)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter]
    rcases hz (q x) with h | h <;> simp [h]
  set w0 : ℝ := ((W.filter (fun x => q x = 0)).card : ℝ) with hw0
  set w1 : ℝ := ((W.filter (fun x => q x = 1)).card : ℝ) with hw1
  set a0 : ℝ := ((A ∩ W.filter (fun x => q x = 0)).card : ℝ) with ha0
  set a1 : ℝ := ((A ∩ W.filter (fun x => q x = 1)).card : ℝ) with ha1
  have hWc : (W.card : ℝ) = w0 + w1 := by
    have := hsplit (fun _ => 1)
    simpa using this
  have hAc : ((A ∩ W).card : ℝ) - δ * W.card = (a0 - δ * w0) + (a1 - δ * w1) := by
    have h1 := hsplit (fun x => (ind A x : ℝ) - δ)
    rw [hS 0, hS 1] at h1
    rw [← h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [ind_sum_aux]
  have hE : (𝔼 x ∈ W, ((ind A x : ℝ) - δ) * (-1 : ℝ) ^ (q x).val)
      = ((a0 - δ * w0) - (a1 - δ * w1)) / W.card := by
    rw [Finset.expect_eq_sum_div_card, hsplit]
    congr 1
    have e0 : ∑ x ∈ W.filter (fun x => q x = 0), ((ind A x : ℝ) - δ) * (-1 : ℝ) ^ (q x).val
        = ∑ x ∈ W.filter (fun x => q x = 0), ((ind A x : ℝ) - δ) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.1 hx).2]; simp
    have e1 : ∑ x ∈ W.filter (fun x => q x = 1), ((ind A x : ℝ) - δ) * (-1 : ℝ) ^ (q x).val
        = - ∑ x ∈ W.filter (fun x => q x = 1), ((ind A x : ℝ) - δ) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.1 hx).2]
      have : (1 : ZMod 2).val = 1 := rfl
      rw [this]; ring
    rw [e0, e1, hS 0, hS 1]; ring
  have hWpos : (0 : ℝ) < W.card := by exact_mod_cast Finset.card_pos.2 hW
  rw [hE, abs_div, abs_of_pos hWpos, le_div_iff₀ hWpos] at hcorr
  have hw0n : 0 ≤ w0 := Nat.cast_nonneg _
  have hw1n : 0 ≤ w1 := Nat.cast_nonneg _
  have hsum : 0 ≤ (a0 - δ * w0) + (a1 - δ * w1) := by rw [← hAc]; linarith
  have ha0z : w0 = 0 → a0 = 0 := by
    intro h
    have h' : (W.filter (fun x => q x = 0)) = ∅ := by
      rw [hw0] at h; exact Finset.card_eq_zero.1 (by exact_mod_cast h)
    rw [ha0, h']; simp
  have ha1z : w1 = 0 → a1 = 0 := by
    intro h
    have h' : (W.filter (fun x => q x = 1)) = ∅ := by
      rw [hw1] at h; exact Finset.card_eq_zero.1 (by exact_mod_cast h)
    rw [ha1, h']; simp
  -- goal reduction
  have key : ∀ b : ZMod 2, 0 < ((W.filter (fun x => q x = b)).card : ℝ) →
      (γ / 4) * W.card ≤ ((A ∩ W.filter (fun x => q x = b)).card : ℝ)
        - δ * ((W.filter (fun x => q x = b)).card : ℝ) →
      ∃ b : ZMod 2, (W.filter (fun x => q x = b)).Nonempty ∧
      δ + (γ / 4) * ((W.card : ℝ) / ((W.filter (fun x => q x = b)).card : ℝ)) ≤
        ((A ∩ W.filter (fun x => q x = b)).card : ℝ) /
          ((W.filter (fun x => q x = b)).card : ℝ) := by
    intro b hpos h
    refine ⟨b, Finset.card_pos.1 (by exact_mod_cast hpos), ?_⟩
    rw [le_div_iff₀ hpos]
    have : (δ + γ / 4 * ((W.card : ℝ) / ((W.filter (fun x => q x = b)).card : ℝ)))
        * ((W.filter (fun x => q x = b)).card : ℝ)
        = δ * ((W.filter (fun x => q x = b)).card : ℝ) + γ / 4 * W.card := by
      field_simp
    rw [this]; linarith
  have habs := le_abs_self ((a0 - δ * w0) - (a1 - δ * w1))
  have habs' := neg_abs_le ((a0 - δ * w0) - (a1 - δ * w1))
  rcases abs_cases ((a0 - δ * w0) - (a1 - δ * w1)) with ⟨h, _⟩ | ⟨h, _⟩
  · -- S0 ≥ S1
    by_cases hw : w0 = 0
    · have := ha0z hw
      have hw1p : 0 < w1 := by rcases hw1n.lt_or_eq with h | h; exact h; linarith
      apply key 1 hw1p
      rw [hw, this] at h hsum hcorr
      nlinarith
    · have hw0p : 0 < w0 := lt_of_le_of_ne hw0n (Ne.symm hw)
      apply key 0 hw0p
      nlinarith
  · by_cases hw : w1 = 0
    · have := ha1z hw
      have hw0p : 0 < w0 := by rcases hw0n.lt_or_eq with h | h; exact h; linarith
      apply key 0 hw0p
      rw [hw, this] at h hsum hcorr
      nlinarith
    · have hw1p : 0 < w1 := lt_of_le_of_ne hw1n (Ne.symm hw)
      apply key 1 hw1p
      nlinarith
