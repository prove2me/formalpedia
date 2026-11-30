-- Prove2me | solution 1 for HKOT23.BHH.dyadic_seed_gap_budget
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-29T23:10:24.649604+00:00
-- url     : https://prove2.me/submissions/1a82351f-d3ed-4682-b77d-b325646ee8d0

import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution (N : ℕ) (hN : 0 < N) (gap : ℝ) (hgap : 0 < gap) :
    let s := ⌈Real.log (4*(N:ℝ)/gap)/Real.log 2⌉₊
    4*(N:ℝ) ≤ ((2^s:ℕ):ℝ)*gap := by
  let s := ⌈Real.log (4*(N:ℝ)/gap)/Real.log 2⌉₊
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : Real.log (4*(N:ℝ)/gap)/Real.log 2 ≤ (s:ℝ) := Nat.le_ceil _
  have hmul := (div_le_iff₀ hlog2).mp hs
  have he := Real.exp_le_exp.mpr hmul
  rw [Real.exp_log (by positivity : 0 < 4*(N:ℝ)/gap),Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
  have hb := (div_le_iff₀ hgap).mp he
  dsimp only
  change 4*(N:ℝ) ≤ ((2^s:ℕ):ℝ)*gap
  exact_mod_cast hb
