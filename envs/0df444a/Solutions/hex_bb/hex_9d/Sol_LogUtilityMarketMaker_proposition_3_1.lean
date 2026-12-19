-- Prove2me | solution 1 for LogUtilityMarketMaker.proposition_3_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:46:39.807779+00:00
-- url     : https://prove2.me/submissions/1645a18a-dd23-4b18-8e85-44202ca5cf4d

import Mathlib
import Definitions.hex_7b.hex_48.Def_LogUtilityMarketMaker_CLUM
open LogUtilityMarketMaker Finset

theorem solution (N : ℕ) (hN : 1 ≤ N) (C0 : ℝ) (hC0 : 0 < C0) (q : Fin N → ℝ)
    (hq : ∀ j, 0 ≤ q j) :
    max C0 (qmax q) ≤ cost C0 q ∧ cost C0 q ≤ qmax q + C0 := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hmax (i : Fin N) : q i ≤ qmax q := le_ciSup (Finite.bddAbove_range q) i
  let S := {c : ℝ | qmax q < c ∧ Real.log C0 ≤ utility q c}
  have card : (0:ℝ) < N := by exact_mod_cast hN
  have mem : qmax q + C0 ∈ S := by
    refine ⟨by linarith, ?_⟩
    unfold utility
    rw [Fintype.card_fin, one_div, le_inv_mul_iff₀ card]
    calc
      _ = ∑ _ : Fin N, Real.log C0 := by simp
      _ ≤ _ := sum_le_sum (fun i _ => Real.log_le_log hC0 (by linarith [hmax i]))
  have low (c : ℝ) (hc : c ∈ S) : max C0 (qmax q) ≤ c := by
    refine max_le ?_ hc.1.le
    by_contra! lt
    have slt : ∑ i : Fin N, Real.log (c - q i) < ∑ _ : Fin N, Real.log C0 := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro i _
      exact Real.log_lt_log (sub_pos.mpr ((hmax i).trans_lt hc.1)) (by linarith [hq i])
    have h := hc.2
    unfold utility at h
    rw [Fintype.card_fin, one_div, le_inv_mul_iff₀ card] at h
    exact (not_lt_of_ge h) (by simpa using slt)
  exact ⟨le_csInf ⟨_, mem⟩ low, csInf_le ⟨_, fun x hx => low x hx⟩ mem⟩
