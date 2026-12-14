-- Prove2me | solution 1 for OAI.NumberTheory.ABC.abc.variants.quality
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T15:14:50.111293+00:00
-- url     : https://prove2.me/submissions/d1dd0802-5f05-4142-a75c-e80b41904a62
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_bf.hex_e6.Def_ABCRadical
import Theorems.hex_51.hex_74.Thm_OAI_NumberTheory_ABC_abc

open OAI.NumberTheory.ABC in
theorem solution (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ quality a b c > (1 + ε)}.Finite := by
  refine (abc ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hcop, hadd, hq⟩
  refine ⟨ha, hb, hc, hcop, hadd, ?_⟩
  have hpos : 0 < radical (a * b * c) := by
    unfold radical
    exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  set r : ℝ := (radical (a * b * c) : ℝ) with hr
  have hr0 : 0 < r := by rw [hr]; exact_mod_cast hpos
  have hlog : 0 < Real.log r := by
    by_contra h
    have hle : Real.log r ≤ 0 := not_lt.mp h
    have hge : 0 ≤ Real.log r := by
      by_contra h2
      have hneg : Real.log r < 0 := not_le.mp h2
      have : quality a b c = Real.log c / Real.log r := rfl
      have hlc : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg (by exact_mod_cast hc)
      have : Real.log c / Real.log r ≤ 0 := div_nonpos_of_nonneg_of_nonpos hlc hneg.le
      unfold quality at hq
      linarith
    have h0 : Real.log r = 0 := le_antisymm hle hge
    unfold quality at hq
    rw [← hr, h0, div_zero] at hq
    linarith
  unfold quality at hq
  rw [← hr] at hq
  have hq' : (1 + ε) * Real.log r < Real.log c := by
    have := (lt_div_iff₀ hlog).mp hq
    exact this
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hr0 _) hc0, Real.log_rpow hr0]
  exact hq'
