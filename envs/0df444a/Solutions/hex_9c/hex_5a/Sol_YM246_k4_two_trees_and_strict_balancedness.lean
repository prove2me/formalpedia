-- Prove2me | solution 1 for YM246.k4_two_trees_and_strict_balancedness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:42:38.337018+00:00
-- url     : https://prove2.me/submissions/5e0bc02c-61a7-4f53-a85a-71ffa3ea4194

import Definitions.hex_e6.hex_6a.Def_Core_9DATBP

open YM246

theorem solution :
    -- T1 = {(0,1), (1,2), (2,3)} has mask 1 + 8 + 32 = 41
    -- T2 = {(0,2), (0,3), (1,3)} has mask 2 + 4 + 16 = 22
    (41 + 22 = 63) ∧
    ((41 &&& 22) = 0) ∧
    (subsetEdges 41).length = 3 ∧ graphRank4 (subsetEdges 41) = 3 ∧
    (subsetEdges 22).length = 3 ∧ graphRank4 (subsetEdges 22) = 3 ∧
    allProperBalanced = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
