-- Prove2me | solution 2 for TreeCoverHarmonicSharp.LHalf_unfold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:09:39.184921+00:00
-- url     : https://prove2.me/submissions/042b9af1-d523-44aa-84db-2e7d296e0d73

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9
import Theorems.hex_a5.hex_36.Thm_TreeCoverHarmonicSharp_LHalfFuel_indep

open TreeCoverHarmonicSharp

theorem solution (k : Nat) (hk : 25 ≤ k) :
    LHalf k = LHalf ((k + 1) / 2) + bGrid (k / 2) := by
  unfold LHalf
  cases k with
  | zero => omega
  | succ n =>
    conv => lhs; unfold LHalfFuel
    have hgt : ¬ (n + 1 ≤ 24) := by omega
    simp only [hgt, ↓reduceIte]
    have hEq := LHalfFuel_indep n ((n + 1 + 1) / 2) ((n + 1 + 1) / 2) (by omega) (Nat.le_refl _)
    rw [hEq]
