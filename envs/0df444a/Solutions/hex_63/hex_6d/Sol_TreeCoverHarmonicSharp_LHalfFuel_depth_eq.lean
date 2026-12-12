-- Prove2me | solution 1 for TreeCoverHarmonicSharp.LHalfFuel_depth_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:09:57.512626+00:00
-- url     : https://prove2.me/submissions/90cdb19a-0a30-4276-9ac7-24a10990ab4d

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem solution (d : Nat) :
    ∀ f k, d ≤ f → k ≤ 23 * 2 ^ d + 1 → LHalfFuel f k = LHalfFuel d k := by
  induction d with
  | zero =>
    intro f k _ hk
    have hk24 : k ≤ 24 := by simpa using hk
    cases f with
    | zero => rfl
    | succ g =>
      unfold LHalfFuel
      simp only [hk24, ↓reduceIte]
  | succ d ih =>
    intro f k hf hk
    cases f with
    | zero => omega
    | succ g =>
      unfold LHalfFuel
      by_cases hle : k ≤ 24
      · simp only [hle, ↓reduceIte]
      · simp only [hle, ↓reduceIte]
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have hhalf : (k + 1) / 2 ≤ 23 * 2 ^ d + 1 := by
          rw [hpow] at hk
          omega
        have hrec := ih g ((k + 1) / 2) (by omega) hhalf
        rw [hrec]
