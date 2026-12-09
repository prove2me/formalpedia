-- Prove2me | solution 1 for KoszulWordleCore.eulerian_row_sum_eq_fact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:10:14.166263+00:00
-- url     : https://prove2.me/submissions/23880a74-6be3-4d8c-ac56-c8736767bb70

import Definitions.hex_b6.hex_d0.Def_KoszulWordleCore_9T0879
import Theorems.hex_6a.hex_f7.Thm_KoszulWordleCore_eulerian_gt_zero
import Theorems.hex_60.hex_8d.Thm_KoszulWordleCore_eulerian_succ_succ

open KoszulWordleCore

theorem solution (n : Nat) :
    sumNatTo n (fun k => eulerian (n + 1) k) = fact (n + 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hinv : ∀ d : Nat, d ≤ m →
        sumNatTo (d + 1) (fun k => eulerian (m + 2) k) =
          (m + 2) * sumNatTo d (fun k => eulerian (m + 1) k) +
          (d + 2) * eulerian (m + 1) (d + 1) := by
      intro d hd
      induction d with
      | zero =>
        change eulerian (m + 2) 0 + eulerian (m + 2) 1 =
          (m + 2) * eulerian (m + 1) 0 + 2 * eulerian (m + 1) 1
        have h0 : eulerian (m + 2) 0 = 1 := rfl
        have h1 : eulerian (m + 1) 0 = 1 := rfl
        have hstep : eulerian (m + 2) 1 = 2 * eulerian (m + 1) 1 + (m + 1) * eulerian (m + 1) 0 := by
          simpa using eulerian_succ_succ (m + 1) 0 (by omega)
        rw [h0, hstep, h1]
        omega
      | succ d' ihd =>
        have hprev := ihd (by omega)
        change sumNatTo (d' + 1) (fun k => eulerian (m + 2) k) + eulerian (m + 2) (d' + 2) =
          (m + 2) * (sumNatTo d' (fun k => eulerian (m + 1) k) + eulerian (m + 1) (d' + 1)) +
          (d' + 3) * eulerian (m + 1) (d' + 2)
        have hstep : eulerian (m + 2) (d' + 2) =
            (d' + 3) * eulerian (m + 1) (d' + 2) + (m - d') * eulerian (m + 1) (d' + 1) := by
          have hraw := eulerian_succ_succ (m + 1) (d' + 1) (by omega)
          have hsub : m + 1 - (d' + 1) = m - d' := by omega
          have h2 : d' + 1 + 1 = d' + 2 := by omega
          have h3 : d' + 1 + 2 = d' + 3 := by omega
          rw [hsub, h2, h3] at hraw
          exact hraw
        rw [hprev, hstep, Nat.mul_add]
        have hcoef : (d' + 2) * eulerian (m + 1) (d' + 1) + (m - d') * eulerian (m + 1) (d' + 1) =
            (m + 2) * eulerian (m + 1) (d' + 1) := by
          rw [← Nat.add_mul]
          have hsum : d' + 2 + (m - d') = m + 2 := by omega
          rw [hsum]
        omega
    have hfull := hinv m (Nat.le_refl m)
    have hzero : eulerian (m + 1) (m + 1) = 0 := eulerian_gt_zero (m + 1) (m + 1) (Nat.le_refl _) (by omega)
    have hf : fact (m + 2) = (m + 2) * fact (m + 1) := rfl
    rw [hfull, hzero, ih, hf]
    omega
