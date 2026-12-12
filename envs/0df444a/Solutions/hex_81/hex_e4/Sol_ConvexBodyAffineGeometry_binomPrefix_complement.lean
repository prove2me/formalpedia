-- Prove2me | solution 1 for ConvexBodyAffineGeometry.binomPrefix_complement
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:49:04.25409+00:00
-- url     : https://prove2.me/submissions/bed31c11-08de-49b6-83ca-c073b8bbb94e

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_d7.hex_24.Thm_ConvexBodyAffineGeometry_binom_pascal_sym
import Theorems.hex_e5.hex_d2.Thm_ConvexBodyAffineGeometry_binom_row_sum_pow2
import Theorems.hex_e3.hex_d6.Thm_ConvexBodyAffineGeometry_choose_sym

open ConvexBodyAffineGeometry

theorem solution (n k : Nat) (hk1 : 1 ≤ k) :
    binomPrefix (n + k) n + binomPrefix (n + k) (k - 1) = 2 ^ (n + k) := by
  have hrev : ∀ t, t ≤ n + k → binomPrefix (n + k) t + binomPrefix (n + k) (n + k - t) = 2 ^ (n + k) + choose (n + k) t := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Nat.sub_zero, binomPrefix]
      rw [binom_row_sum_pow2 (n + k), binom_pascal_sym.1 (n + k)]
      omega
    | succ t' iht =>
      intro ht
      have ihprev := iht (by omega)
      have hstep : n + k - t' = (n + k - (t' + 1)) + 1 := by omega
      rw [hstep] at ihprev
      simp only [binomPrefix] at ihprev ⊢
      have hc2 := choose_sym (n + k) t' (by omega)
      rw [hstep] at hc2
      omega
  have hval := hrev k (by omega)
  have hnk : n + k - k = n := by omega
  rw [hnk] at hval
  have hk_eq : k = (k - 1) + 1 := by omega
  conv at hval => lhs; lhs; rw [hk_eq]
  simp only [binomPrefix] at hval
  rw [← hk_eq] at hval
  omega
