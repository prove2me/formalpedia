-- Prove2me | solution 1 for N4Code.lin_cumulative_criterion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:43:36.857471+00:00
-- url     : https://prove2.me/submissions/e84e453f-d254-4dca-9596-c219c5676dc9

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_13.hex_0a.Thm_N4Code_lin_lambda_diff_one_column
import Theorems.hex_04.hex_35.Thm_N4Code_lin_Psi_real
import Theorems.hex_06.hex_cc.Thm_N4Code_abel_sum


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (t : Fin n)
    (hcol : C t = col3) (hcol' : C' t = col5)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    (hΨ : ∀ d ∈ Finset.Icc 1 n, linPsi C t d = 0) : UniversalEqual C' C := by
  intro ε hε0 hε1
  apply sub_eq_zero.mp
  rw [lin_lambda_diff_one_column C C' t hcol hcol' hsame ε hε0 hε1]
  have hSum : (∑ d ∈ Finset.Icc 1 n,
      ((linAlpha3 C t d : ℝ) - (linAlpha5 C t (d - 1) : ℝ)) * (ε / (1 - ε)) ^ (d - 1)) = 0 := by
    rw [abel_sum (fun i => (linAlpha3 C t i : ℝ) - (linAlpha5 C t (i - 1) : ℝ)) (ε / (1 - ε))]
    by_cases hn : n = 0
    · subst n
      simp
    · have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
      have hterm1 : (∑ i ∈ Finset.Icc 1 n,
          ((linAlpha3 C t i : ℝ) - (linAlpha5 C t (i - 1) : ℝ))) * (ε / (1 - ε)) ^ (n - 1) = 0 := by
        rw [lin_Psi_real C t n hn1, hΨ n (by simp [Finset.mem_Icc, hn1])]
        norm_num
      have hterm2 : (∑ d ∈ Finset.Icc 1 (n - 1),
          (∑ i ∈ Finset.Icc 1 d, ((linAlpha3 C t i : ℝ) - (linAlpha5 C t (i - 1) : ℝ))) *
            ((ε / (1 - ε)) ^ (d - 1) - (ε / (1 - ε)) ^ d)) = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd2 : d ≤ n - 1 := (Finset.mem_Icc.mp hd).2
        have hdn : d ≤ n := by omega
        rw [lin_Psi_real C t d hd1, hΨ d (by simp [Finset.mem_Icc, hd1, hdn])]
        norm_num
      rw [hterm1, hterm2]
      ring
  rw [hSum]
  ring
end N4Code
