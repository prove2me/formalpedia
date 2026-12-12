-- Prove2me | solution 1 for KSumFreeDilatesSharp.conjD_case0_caseC_caseD_strict_gaps
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:23:10.792386+00:00
-- url     : https://prove2.me/submissions/d2578eab-cf18-4f4d-939b-e265c78ad952

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem solution (D aP bP aN bN muP muN : Int)
    (hD : 0 < D) :
    -- Case 0 (one-sided Brunn-Minkowski): 5*muP <= 3*bP - 2*aP, 9*bP <= 2*D + 3*aP, D <= 9*aP
    ((D ≤ 9 * aP → 9 * bP ≤ 2 * D + 3 * aP → 5 * muP ≤ 3 * bP - 2 * aP →
        9 * muP ≤ D ∧ (27 * bP < 7 * D → 9 * muP < D))) ∧
    -- Case C1 (both P and N span lo & hi):
    ((D ≤ 9 * aP → 9 * bP ≤ 2 * D + 3 * aP →
      D ≤ 9 * aN → 9 * bN ≤ 2 * D + 3 * aN →
      9 * muP ≤ 9 * (bP - aP) - D - 3 * (bN - aN) →
      9 * muN ≤ 9 * (bN - aN) - D - 3 * (bP - aP) →
      aP ≤ bP → aN ≤ bN →
        27 * (muP + muN) ≤ 2 * D)) ∧
    -- Case C2 (P spans both lo & hi, N purely lo):
    ((D ≤ 9 * aP → 9 * bP ≤ 2 * D + 3 * aP →
      D ≤ 9 * aN → D - aN < 3 * bP → 9 * bN + 3 * bP ≤ 2 * D →
      9 * muP ≤ 9 * (bP - aP) - D - 3 * (bN - aN) →
      muN ≤ bN - aN →
        243 * (muP + muN) ≤ 11 * D)) ∧
    -- Case C3 (P spans both lo & hi, N purely hi):
    ((D ≤ 9 * aP → 9 * bP ≤ 2 * D + 3 * aP →
      9 * bN ≤ 2 * D + 3 * aN → D ≤ 3 * aN + aP → 9 * aP + 3 * bN < 2 * D →
      9 * muP ≤ 9 * (bP - aP) - D - 3 * (bN - aN) →
      muN ≤ bN - aN →
        351 * (muP + muN) < 19 * D)) ∧
    -- Case D (P purely hi, N purely lo):
    ((D ≤ 3 * aP + aN → 9 * bN + 3 * bP ≤ 2 * D →
      9 * bP ≤ 2 * D + 3 * aP → D ≤ 9 * aN →
      muP ≤ bP - aP → muN ≤ bN - aN →
        243 * (muP + muN) ≤ 7 * D)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ha hb hbm
    exact ⟨by omega, fun hlt => by omega⟩
  · intro _ _ _ _ _ _ _ _
    omega
  · intro _ _ _ _ _ _ _
    omega
  · intro _ _ _ _ _ _ _
    omega
  · intro _ _ _ _ _ _
    omega
