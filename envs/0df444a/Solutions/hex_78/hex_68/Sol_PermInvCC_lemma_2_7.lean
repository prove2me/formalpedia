-- Prove2me | solution 1 for PermInvCC.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:56:37.362027+00:00
-- url     : https://prove2.me/submissions/ebce0280-2050-4a9c-bd58-d3f7beb9464c

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_29.hex_d9.Def_PermInvCC_Phi

open Set

theorem solution (n : ℕ) (hn : 2 ≤ n) :
    StrictMonoOn (PermInvCC.Phi n) (Set.Ioi 0) ∧
    (∀ D s : ℝ, 1 ≤ D → 0 < s →
      PermInvCC.Phi n (D * s) ≤ D * PermInvCC.Phi n s) ∧
    (∀ s : ℝ, 1 ≤ s →
      max s (Real.logb 2 ((n : ℝ) + 2)) ≤ PermInvCC.Phi n s) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmono : StrictMonoOn (PermInvCC.Phi n) (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    have ha : 0 ≤ x / y := le_of_lt (div_pos hx0 hy0)
    have hb : 0 ≤ 1 - x / y := by
      have : x / y < 1 := (div_lt_one hy0).mpr hxy
      linarith
    have hsum : x / y + (1 - x / y) = 1 := by ring
    have hp : (0 : ℝ) < 2 + n / x := by positivity
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2
      hp (show (0 : ℝ) < 2 by norm_num) ha hb hsum
    simp only [smul_eq_mul] at hconc
    have harg : x / y * (2 + (n : ℝ) / x) + (1 - x / y) * 2 =
        2 + (n : ℝ) / y := by
      field_simp [ne_of_gt hx0, ne_of_gt hy0]
      <;> ring
    rw [harg] at hconc
    have hscaled := mul_le_mul_of_nonneg_left hconc (le_of_lt hy0)
    have hleft : y * (x / y * Real.log (2 + (n : ℝ) / x) +
        (1 - x / y) * Real.log 2) =
        x * Real.log (2 + (n : ℝ) / x) + (y - x) * Real.log 2 := by
      field_simp [ne_of_gt hy0]
      <;> ring
    rw [hleft] at hscaled
    have hstrict : x * Real.log (2 + (n : ℝ) / x) <
        y * Real.log (2 + (n : ℝ) / y) := by
      have : 0 < (y - x) * Real.log 2 := mul_pos (sub_pos.mpr hxy) hlog2
      linarith
    simpa only [PermInvCC.Phi, Real.logb, ← mul_div_assoc,
      div_lt_div_iff_of_pos_right hlog2] using hstrict
  refine ⟨hmono, ?_, ?_⟩
  · intro D s hD hs
    have hD0 : 0 < D := lt_of_lt_of_le (by norm_num) hD
    have hDs : s ≤ D * s := by nlinarith
    have hdiv : (n : ℝ) / (D * s) ≤ (n : ℝ) / s :=
      div_le_div_of_nonneg_left hn0 hs hDs
    have hlog : Real.logb 2 (2 + (n : ℝ) / (D * s)) ≤
        Real.logb 2 (2 + (n : ℝ) / s) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    calc
      PermInvCC.Phi n (D * s) ≤
          (D * s) * Real.logb 2 (2 + (n : ℝ) / s) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = D * PermInvCC.Phi n s := by unfold PermInvCC.Phi; ring
  · intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
    apply max_le
    · have hlog : (1 : ℝ) ≤ Real.logb 2 (2 + (n : ℝ) / s) := by
        have h := Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num)
          (show (0 : ℝ) < 2 by norm_num)
          (show (2 : ℝ) ≤ 2 + (n : ℝ) / s by
            linarith [div_nonneg hn0 (le_of_lt hs0)])
        simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
      simpa only [PermInvCC.Phi, mul_one] using
        mul_le_mul_of_nonneg_left hlog (le_of_lt hs0)
    · have h := hmono.monotoneOn (show (1 : ℝ) ∈ Ioi 0 by norm_num)
        hs0 hs
      simpa [PermInvCC.Phi, add_comm] using h
