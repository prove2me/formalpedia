-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.sum1_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:14:57.72082+00:00
-- url     : https://prove2.me/submissions/92aeaafb-4c3a-47ac-a7f5-34d90430a640

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_e6.hex_a9.Thm_ShapiroKaramataAczelVascGeometry_sum1_add

open ShapiroKaramataAczelVascGeometry

theorem solution (F : Nat → Nat → Int) :
    ∀ m n : Nat, sum1 (fun i => sum1 (fun j => F i j) n) m = sum1 (fun j => sum1 (fun i => F i j) m) n
  | 0, n => by
    simp only [sum1]
    induction n with
    | zero => simp [sum1]
    | succ r ihr => simp only [sum1, ← ihr]; omega
  | m + 1, n => by
    rw [sum1, solution F m n]
    have hstep : ∀ k : Nat,
        sum1 (fun j => sum1 (fun i => F i j) m) k + sum1 (fun j => F (m + 1) j) k
          = sum1 (fun j => sum1 (fun i => F i j) m + F (m + 1) j) k := by
      intro k; exact (sum1_add _ _ k).symm
    rw [hstep n]
    rfl
