-- Prove2me | solution 1 for AHU.UnionFind.corollary_lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T15:06:23.265056+00:00
-- url     : https://prove2.me/submissions/7035cb34-a4da-4059-a6f7-80723a5f0816

import Mathlib
import Definitions.hex_95.hex_e3.Def_AHU_UnionFind_Algorithm43
import Definitions.hex_9f.hex_dc.Def_AHU_UnionFind_Rank
import Theorems.hex_e9.hex_66.Thm_AHU_UnionFind_lemma_4_2

open AHU.UnionFind

theorem solution {n : ℕ} (tie : ℕ → Bool) (σ : List (Instr n)) (s' : State n)
    (hs' : IsRankForest tie σ s') (v : Fin n) :
    (rank s' v : ℝ) ≤ Real.logb 2 n := by
  classical
  have h42 := AHU.UnionFind.lemma_4_2 tie σ s' hs' (rank s' v)
  have hmem : v ∈ Finset.univ.filter (fun w : Fin n => rank s' w = rank s' v) := by
    simp
  have hcard_ge : (1 : ℝ) ≤ ((Finset.univ.filter (fun w : Fin n => rank s' w = rank s' v)).card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨v, hmem⟩
  have hle_div : (1 : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (rank s' v) := le_trans hcard_ge h42
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (rank s' v) := by positivity
  have hpow_le : (2 : ℝ) ^ (rank s' v) ≤ (n : ℝ) := by
    rwa [le_div_iff₀ hpow_pos, one_mul] at hle_div
  have hlog : Real.logb 2 ((2 : ℝ) ^ (rank s' v)) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hpow_pos hpow_le
  have hlog_pow : Real.logb 2 ((2 : ℝ) ^ (rank s' v)) = (rank s' v : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  linarith
