-- Prove2me | solution 1 for PureDPQR.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:37:12.231789+00:00
-- url     : https://prove2.me/submissions/36338cd1-3009-426a-866c-3e517d81a213

import Mathlib
import Definitions.hex_f6.hex_a6.Def_PureDPQR_tvDist

open PureDPQR

lemma lemma13_gibbs {m : ℕ} (p q : Fin m → ℝ) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (hq0 : ∀ j, 0 < q j) (hq1 : ∑ j, q j ≤ 1) : 0 ≤ kl p q := by
  set S := Finset.univ.filter (fun j => 0 < p j)
  have hSp : ∑ j ∈ S, p j = 1 := by
    rw [← hp1, Finset.sum_filter_of_ne]
    intro j _ hj
    exact lt_of_le_of_ne (hp0 j) (Ne.symm hj)
  have hSq : ∑ j ∈ S, q j ≤ 1 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ => (hq0 j).le)) hq1
  have hterm : ∀ j ∈ S, p j - q j ≤ p j * Real.log (p j / q j) := by
    intro j hj
    have hpj : 0 < p j := (Finset.mem_filter.mp hj).2
    have hqj := hq0 j
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hpj hqj)
    rw [inv_div] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hpj.le
    have h3 : p j * (1 - q j / p j) = p j - q j := by field_simp
    linarith
  have := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib] at this
  unfold kl
  linarith

theorem solution {m : ℕ} (p q : Fin m → ℝ) (hp : p ∈ stdSimplex ℝ (Fin m))
    (hq : q ∈ stdSimplex ℝ (Fin m)) (hq0 : ∀ j, 0 < q j) :
    0 ≤ kl p q ∧
      0 ≤ -∑ j ∈ Finset.univ.filter (fun j => 0 < p j), p j * Real.log (p j) ∧
      -∑ j ∈ Finset.univ.filter (fun j => 0 < p j), p j * Real.log (p j) ≤ Real.log m ∧
      kl p (fun _ => 1 / (m : ℝ)) ≤ Real.log m := by
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨_, hq1⟩ := hq
  set S := Finset.univ.filter (fun j => 0 < p j)
  have hm : (0 : ℝ) < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hp1
    · exact_mod_cast h
  have hH : 0 ≤ -∑ j ∈ S, p j * Real.log (p j) := by
    rw [neg_nonneg]
    apply Finset.sum_nonpos
    intro j _
    have hle : p j ≤ 1 := hp1 ▸ Finset.single_le_sum (fun i _ => hp0 i) (Finset.mem_univ j)
    exact mul_nonpos_of_nonneg_of_nonpos (hp0 j) (Real.log_nonpos (hp0 j) hle)
  have hSp : ∑ j ∈ S, p j = 1 := by
    rw [← hp1, Finset.sum_filter_of_ne]
    intro j _ hj
    exact lt_of_le_of_ne (hp0 j) (Ne.symm hj)
  have hU : kl p (fun _ => 1 / (m : ℝ)) = Real.log m - -∑ j ∈ S, p j * Real.log (p j) := by
    unfold kl
    have : ∀ j ∈ S, p j * Real.log (p j / (1 / (m : ℝ))) =
        p j * Real.log (p j) + p j * Real.log m := by
      intro j hj
      have hpj : 0 < p j := (Finset.mem_filter.mp hj).2
      rw [div_div_eq_mul_div, div_one, Real.log_mul hpj.ne' hm.ne']
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul, hSp]
    ring
  have hG : 0 ≤ kl p (fun _ => 1 / (m : ℝ)) :=
    lemma13_gibbs p _ hp0 hp1 (fun _ => by positivity)
      (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; field_simp; rfl)
  refine ⟨lemma13_gibbs p q hp0 hp1 hq0 hq1.le, hH, ?_, ?_⟩
  · linarith
  · linarith
