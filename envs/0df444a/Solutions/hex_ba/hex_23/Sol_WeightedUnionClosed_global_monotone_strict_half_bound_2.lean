-- Prove2me | solution 2 for WeightedUnionClosed.global_monotone_strict_half_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:44:36.566184+00:00
-- url     : https://prove2.me/submissions/c1c18cd5-ad2a-4273-88ea-c4af13fd7d58

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE
import Theorems.hex_74.hex_2e.Thm_WeightedUnionClosed_sumRange_add

open WeightedUnionClosed

theorem solution (N : Nat) (hN : 0 < N) (wWithout wWith : Nat → Nat)
    (hmon : ∀ i, i < N → wWithout i ≤ wWith i)
    (hstrict0 : wWithout 0 < wWith 0) :
    sumRange (fun i => wWithout i + wWith i) N < 2 * sumRange wWith N := by
  rw [sumRange_add]
  have hlt : sumRange wWithout N < sumRange wWith N := by
    induction N with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp [sumRange]; exact hstrict0
      | succ k' =>
        have hk : sumRange wWithout (k' + 1) < sumRange wWith (k' + 1) :=
          ih (Nat.succ_pos k') (fun i hi => hmon i (Nat.lt_succ_of_lt hi))
        have hlast : wWithout (k' + 1) ≤ wWith (k' + 1) := hmon (k' + 1) (Nat.lt_succ_self _)
        change sumRange wWithout (k' + 1) + wWithout (k' + 1) <
            sumRange wWith (k' + 1) + wWith (k' + 1)
        omega
  omega
