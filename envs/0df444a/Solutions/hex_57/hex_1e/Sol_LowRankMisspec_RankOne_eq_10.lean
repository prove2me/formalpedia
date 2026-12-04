-- Prove2me | solution 1 for LowRankMisspec.RankOne.eq_10
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:20:47.596311+00:00
-- url     : https://prove2.me/submissions/c0b51851-c107-4856-9cb9-c1cd7284eb65

import Mathlib
import Definitions.hex_b5.hex_86.Def_LowRankMisspec_RankOne_Laws
import Definitions.hex_d7.hex_d9.Def_LowRankMisspec_RankOne_Divergences

open LowRankMisspec.RankOne

theorem solution {σ T : ℕ} (R H : Str σ T → ℝ) (hR : IsLaw R) (hH : IsLaw H) :
    (∀ x, 0 ≤ tvLoss R H x ∧ tvLoss R H x ≤ 1) ∧
      ∑ x, R x * tvLoss R H x =
        ∑ x ∈ Finset.univ.filter (fun x => 0 < R x), max (R x - H x) 0 ∧
      ∑ x ∈ Finset.univ.filter (fun x => 0 < R x), max (R x - H x) 0 =
        ∑ x, max (R x - H x) 0 ∧
      ∑ x, max (R x - H x) 0 = 1 / 2 * l1 R H := by
  obtain ⟨hR0, hR1⟩ := hR
  obtain ⟨hH0, hH1⟩ := hH
  have hterm : ∀ x, R x * tvLoss R H x = if 0 < R x then max (R x - H x) 0 else 0 := by
    intro x
    unfold tvLoss
    split_ifs with h
    · rw [mul_max_of_nonneg _ _ h.le, mul_zero]
      congr 1
      field_simp
    · simp
  refine ⟨fun x => ?_, ?_, ?_, ?_⟩
  · unfold tvLoss
    split_ifs with h
    · refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
      have : 0 ≤ H x / R x := div_nonneg (hH0 x) h.le
      linarith
    · exact ⟨le_refl _, zero_le_one⟩
  · rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => hterm x
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rfl
    · have h0 : R x = 0 := le_antisymm (not_lt.mp h) (hR0 x)
      rw [h0, zero_sub]
      exact (max_eq_right (by linarith [hH0 x])).symm
  · have e : ∀ x, max (R x - H x) 0 = 1 / 2 * (R x - H x) + 1 / 2 * |R x - H x| := by
      intro x
      rcases le_total 0 (R x - H x) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    unfold l1
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hR1, hH1]
    ring
