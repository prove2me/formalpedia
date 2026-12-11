-- Prove2me | solution 1 for WeightedUnionClosed.global_monotone_strict_half_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:40:46.057837+00:00
-- url     : https://prove2.me/submissions/63f8889c-476b-4181-9e23-876b66e3602f

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem half (N : Nat) (wWithout wWith : Nat → Nat)
    (hmon : ∀ i, i < N → wWithout i ≤ wWith i) :
    sumRange (fun i => wWithout i + wWith i) N ≤ 2 * sumRange wWith N := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have h1 := ih fun i hi => hmon i (Nat.lt_succ_of_lt hi)
    have h2 := hmon k (Nat.lt_succ_self k)
    show sumRange (fun i => wWithout i + wWith i) k + (wWithout k + wWith k) ≤ 2 * (sumRange wWith k + wWith k)
    omega

theorem solution (N : Nat) (hN : 0 < N) (wWithout wWith : Nat → Nat)
    (hmon : ∀ i, i < N → wWithout i ≤ wWith i)
    (hstrict0 : wWithout 0 < wWith 0) :
    sumRange (fun i => wWithout i + wWith i) N < 2 * sumRange wWith N := by
  have key : ∀ M, 0 < M → (∀ i, i < M → wWithout i ≤ wWith i) →
      sumRange (fun i => wWithout i + wWith i) M < 2 * sumRange wWith M := by
    intro M hM hm
    induction M with
    | zero => omega
    | succ k ih =>
      show sumRange (fun i => wWithout i + wWith i) k + (wWithout k + wWith k) < 2 * (sumRange wWith k + wWith k)
      have h2 := hm k (Nat.lt_succ_self k)
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · show 0 + (wWithout 0 + wWith 0) < 2 * (0 + wWith 0)
        omega
      · have := ih hk fun i hi => hm i (Nat.lt_succ_of_lt hi)
        omega
  exact key N hN hmon
