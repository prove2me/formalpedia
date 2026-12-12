-- Prove2me | solution 1 for KSumFreeDilatesSharp.conjD_caseA_bound_and_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:22:42.694303+00:00
-- url     : https://prove2.me/submissions/23e87493-64ad-437f-b6e3-dbebc067934e

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem solution (D aP bP aN bN : Int)
    (haP : D ≤ 9 * aP)
    (haN : D ≤ 9 * aN)
    (hbP : 9 * bP + 3 * bN ≤ 2 * D)
    (hbN : 9 * bN + 3 * bP ≤ 2 * D) :
    9 * ((bP - aP) + (bN - aN)) ≤ D ∧
    (9 * ((bP - aP) + (bN - aN)) = D →
      9 * aP = D ∧ 9 * aN = D ∧ 6 * bP = D ∧ 6 * bN = D) := by
  refine ⟨by omega, fun heq => ⟨by omega, by omega, by omega, by omega⟩⟩
