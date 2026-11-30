-- Prove2me | solution 1 for IntroDelayAMDP.lemma_A_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:12:45.274904+00:00
-- url     : https://prove2.me/submissions/57874b82-2fb6-4359-8aa9-ba5c6d115d58

import Mathlib
import Definitions.hex_87.hex_17.Def_IntroDelayAMDP_LayeredSpace
import Definitions.hex_09.hex_c0.Def_IntroDelayAMDP_IsTransition
import Definitions.hex_88.hex_df.Def_IntroDelayAMDP_IsPolicy
import Definitions.hex_43.hex_d2.Def_IntroDelayAMDP_occS

open IntroDelayAMDP

namespace A13Aux

theorem occS_flow {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}
    (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) (s' : St) :
    ∑ s, ∑ a, occS L P π s * π s a * P s a s' =
      if L.layer s' = 0 then 0 else occS L P π s' := by
  rcases Nat.eq_zero_or_pos (L.layer s') with h0 | hpos
  · rw [if_pos h0]
    apply Finset.sum_eq_zero; intro s _; apply Finset.sum_eq_zero; intro a _
    by_cases hPs : P s a s' = 0
    · simp [hPs]
    · have := hP.2.1 s a s' hPs; omega
  · rw [if_neg (by omega)]
    obtain ⟨n, hn⟩ : ∃ n, L.layer s' = n + 1 := ⟨L.layer s' - 1, by omega⟩
    unfold occS; rw [hn, occIter]
    apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro a _
    by_cases hPs : P s a s' = 0
    · simp [hPs]
    · have := hP.2.1 s a s' hPs
      have hl : L.layer s = n := by omega
      rw [hl]

theorem occIter_nonneg {St A : Type} [Fintype St] [DecidableEq St] [Fintype A]
    (P : St → A → St → ℝ) (hP : ∀ s a s', 0 ≤ P s a s') (π : St → A → ℝ) (hπ : ∀ s a, 0 ≤ π s a)
    (s0 : St) : ∀ n s, 0 ≤ occIter P π s0 n s := by
  intro n; induction n with
  | zero => intro s; simp only [occIter]; split_ifs <;> norm_num
  | succ n ih =>
    intro s'; simp only [occIter]
    exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (ih s) (hπ s a)) (hP s a s')

theorem occS_s0 {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}
    (L : LayeredSpace St H) (P : St → A → St → ℝ) (π : St → A → ℝ) :
    occS L P π L.s0 = 1 := by
  unfold occS; rw [L.layer_s0]; simp [occIter]

/-- telescoping: `∑ q Bbar - ∑ q π P Bbar = Bbar s0` -/
theorem telescope {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}
    (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) (f : St → ℝ) :
    ∑ s, occS L P π s * f s - ∑ s, occS L P π s * ∑ a, π s a * ∑ s', P s a s' * f s' =
      f L.s0 := by
  have h1 : ∑ s, occS L P π s * ∑ a, π s a * ∑ s', P s a s' * f s' =
      ∑ s', (∑ s, ∑ a, occS L P π s * π s a * P s a s') * f s' := by
    have e1 : ∀ s, occS L P π s * ∑ a, π s a * ∑ s', P s a s' * f s' =
        ∑ a, ∑ s', occS L P π s * π s a * P s a s' * f s' := by
      intro s; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro s' _; ring
    simp_rw [e1, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun s _ => Finset.sum_comm), Finset.sum_comm]
  rw [h1]
  simp_rw [occS_flow L P hP π]
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single L.s0]
  · rw [L.layer_s0, if_pos rfl, occS_s0]; ring
  · intro s _ hs
    have : L.layer s ≠ 0 := fun h => hs (L.layer_zero s h)
    rw [if_neg this]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

end A13Aux

open A13Aux in
theorem solution {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}
    (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (πk πstar : St → A → ℝ) (hπk : IsPolicy πk) (hπstar : IsPolicy πstar)
    (b : St → ℝ) (B : St → A → ℝ) :
    ((∀ s a, b s + ∑ s', P s a s' * ∑ a', πk s' a' * B s' a' ≤ B s a) →
      ∑ s, occS L P πstar s * ∑ a, (πk s a - πstar s a) * B s a ≤
        ∑ a, πk L.s0 a * B L.s0 a - ∑ s, occS L P πstar s * b s) ∧
    ((∀ s a, B s a = b s + ∑ s', P s a s' * ∑ a', πk s' a' * B s' a') →
      ∑ a, πk L.s0 a * B L.s0 a = ∑ s, occS L P πk s * b s) := by
  set Bbar : St → ℝ := fun s => ∑ a, πk s a * B s a with hBbar
  constructor
  · intro hB
    have hq : ∀ s, 0 ≤ occS L P πstar s := fun s =>
      occIter_nonneg P hP.1 πstar (fun s a => (hπstar s).1 a) L.s0 _ s
    have key : ∀ s, occS L P πstar s * ∑ a, (πk s a - πstar s a) * B s a ≤
        occS L P πstar s * Bbar s - occS L P πstar s * b s -
          occS L P πstar s * ∑ a, πstar s a * ∑ s', P s a s' * Bbar s' := by
      intro s
      have h2 : b s + ∑ a, πstar s a * ∑ s', P s a s' * Bbar s' ≤ ∑ a, πstar s a * B s a := by
        have : b s = ∑ a, πstar s a * b s := by rw [← Finset.sum_mul, (hπstar s).2, one_mul]
        rw [this, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro a _
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hB s a) ((hπstar s).1 a)
      have h3 : ∑ a, (πk s a - πstar s a) * B s a = Bbar s - ∑ a, πstar s a * B s a := by
        simp only [hBbar, sub_mul, Finset.sum_sub_distrib]
      rw [h3]; nlinarith [hq s]
    have := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => key s
    have ht := telescope L P hP πstar Bbar
    simp only [Finset.sum_sub_distrib] at this
    show _ ≤ Bbar L.s0 - _
    linarith
  · intro hB
    have ht := telescope L P hP πk Bbar
    have h2 : ∀ s, Bbar s = b s + ∑ a, πk s a * ∑ s', P s a s' * Bbar s' := by
      intro s
      simp only [hBbar]
      rw [Finset.sum_congr rfl (fun a _ => by rw [hB s a, mul_add]), Finset.sum_add_distrib,
        ← Finset.sum_mul, (hπk s).2, one_mul]
    have h3 : ∑ s, occS L P πk s * Bbar s =
        ∑ s, occS L P πk s * b s + ∑ s, occS L P πk s * ∑ a, πk s a * ∑ s', P s a s' * Bbar s' := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro s _; rw [h2 s]; ring
    show Bbar L.s0 = _
    linarith
