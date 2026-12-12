-- Prove2me | solution 1 for KSumFreeDilatesSharp.conjD_sharp_L1_stability_and_exact_attainment
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:24:52.308687+00:00
-- url     : https://prove2.me/submissions/3b513400-fec9-4320-9924-2b7c8944069e

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem solution
    (D aP bP aN bN muP muN Pout Nout delta symDiff e1P e2P e1N e2N : Int) :
    -- (1) Case A: sharp 7/4 stability via disjointness hole bound 3*e1 + e2 >= 2*max(b - 1/6, 0)
    ((D ≤ 9 * aP → D ≤ 9 * aN →
      9 * bP + 3 * bN ≤ 2 * D → 9 * bN + 3 * bP ≤ 2 * D →
      0 ≤ e1P → 0 ≤ e2P → 3 * (3 * e1P + e2P) ≥ max (6 * bP - D) 0 →
      0 ≤ e1N → 0 ≤ e2N → 3 * (3 * e1N + e2N) ≥ max (6 * bN - D) 0 →
      9 * muP ≤ 9 * bP - D - 9 * (e1P + e2P) → 9 * muN ≤ 9 * bN - D - 9 * (e1N + e2N) →
      9 * delta = D - 9 * (muP + muN) →
      0 ≤ Pout → 6 * Pout ≤ max (6 * bP - D) 0 →
      0 ≤ Nout → 6 * Nout ≤ max (6 * bN - D) 0 →
      symDiff = delta + 2 * (Pout + Nout) →
        4 * symDiff ≤ 7 * delta)) ∧
    -- (2) Case B: sharp 4 stability: mu(A Delta B_1) = delta + 2*(Pout + Nout) <= 4 * delta
    ((D ≤ 3 * aP + aN → D ≤ 3 * aN + aP →
      9 * bP ≤ 2 * D + 3 * aP → 9 * bN ≤ 2 * D + 3 * aN →
      muP ≤ bP - aP → muN ≤ bN - aN →
      9 * delta = D - 9 * (muP + muN) →
      36 * Pout ≤ 9 * max (D - 4 * aP) 0 + max (36 * bP - 11 * D) 0 →
      36 * Nout ≤ 9 * max (D - 4 * aN) 0 + max (36 * bN - 11 * D) 0 →
      symDiff = delta + 2 * (Pout + Nout) →
        symDiff ≤ 4 * delta)) ∧
    -- (3) Global unconditional bound in Cases 0, C, D (where 108 * delta >= D):
    ((D ≤ 108 * delta → 9 * symDiff ≤ 2 * D - 9 * delta →
        symDiff ≤ 23 * delta)) ∧
    -- (4) Exact 1-parameter attainment of constants 7/4 (Case A) and 4 (Case B):
    (∀ eps : Int, 0 ≤ eps →
      -- Case A (scaled by 3): delta = 8*eps, symDiff = (2*eps + 3*eps) + 9*eps = 14*eps => 4*symDiff = 7*delta
      (4 * ((2 * eps + 3 * eps) + 9 * eps) = 7 * (8 * eps)) ∧
      -- Case B (scaled by 3): delta = 4*eps, symDiff = (3*eps + eps) + (9*eps + 3*eps) = 16*eps = 4*delta
      ((3 * eps + eps) + (9 * eps + 3 * eps) = 4 * (4 * eps))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; omega
  · intro _ _ _ _ _ _ _ _ _ _; omega
  · intro _ _; omega
  · intro eps _; exact ⟨by omega, by omega⟩
