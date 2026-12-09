-- Prove2me | solution 1 for Cycbp.PP_adj_of_inSig_even
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:45:22.303174+00:00
-- url     : https://prove2.me/submissions/caabf36d-7fd1-4a3b-9ad1-48f037cecabf

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Theorems.hex_7a.hex_5e.Thm_Cycbp_PP1_adj
import Theorems.hex_1e.hex_c5.Thm_Cycbp_EvPath_PP_of_inSig_e

open Cycbp
open SimpleGraph

theorem solution {k n : ℕ} (hk : 4 ≤ k) (heven : Even k) (hn : 2 * (k - 1) ≤ n)
    {i : ℕ} (hi : 1 ≤ i) {x y : Fin n} (hxy : x.val < y.val)
    (hX : InSig k (((k : ℤ) - 1) ^ i - ((y.val : ℤ) - x.val))) : (PP k n i).Adj x y := by
  rcases (by omega : i = 1 ∨ 2 ≤ i) with rfl | h2
  · obtain ⟨α, β, h⟩ := hX
    rw [pow_one] at h
    have hk' : (4 : ℤ) ≤ k := by exact_mod_cast hk
    have hd : (1 : ℤ) ≤ (y.val : ℤ) - x.val := by
      have : x.val + 1 ≤ y.val := hxy
      have : ((x.val + 1 : ℕ) : ℤ) ≤ (y.val : ℤ) := by exact_mod_cast this
      push_cast at this; linarith
    have hα0 : (0 : ℤ) ≤ α := by positivity
    have hβ : β = 0 := by
      by_contra hb
      have : (1 : ℤ) ≤ β := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb
      nlinarith
    subst hβ
    rcases (by omega : α = 0 ∨ α = 1 ∨ 2 ≤ α) with rfl | rfl | h2
    · simp only [Nat.cast_zero, zero_mul, add_zero] at h
      exact (PP1_adj (by omega)).mpr (by omega)
    · simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] at h
      exact (PP1_adj (by omega)).mpr (by omega)
    · have : (2 : ℤ) ≤ α := by exact_mod_cast h2
      nlinarith
  · exact EvPath.PP_of_inSig_e hk heven hn h2 hxy hX
