-- Prove2me | solution 1 for Lu2026OA.dm_small
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:45:59.307196+00:00
-- url     : https://prove2.me/submissions/54392470-f194-4a25-bb4b-6902a2cb2bda

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib
open Lu2026OA

theorem solution :
    HasDMAdder (ZMod (3 * 5)) ∧ HasDMAdder (ZMod (3 * 7)) ∧ HasDMAdder (ZMod (3 * 11)) ∧
      HasDMAdder (ZMod (3 * 13)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun i (j : ZMod (3 * 5)) => (((([[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[0,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[0,10,14,7,2,13,1,6,9,14,2,13,8,1,5],[3,9,6,9,13,6,1,12,7,11,6,3,9,11,14]] : List (List ℕ)).getD i.val []).getD j.val 0 : ℕ) : ZMod (3 * 5)), fun (j : ZMod (3 * 5)) => ((([12,6,5,14,10,11,3,2,9,0,7,4,13,8,1] : List ℕ).getD j.val 0 : ℕ) : ZMod (3 * 5)), ?_, ?_⟩
    · unfold IsDiffMatrix
      set_option maxRecDepth 100000 in
      decide +kernel
    · unfold IsAdder withAdder
      unfold IsDiffMatrix
      set_option maxRecDepth 100000 in
      decide +kernel
  · refine ⟨fun i (j : ZMod (3 * 7)) => (((([[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],[0,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[0,3,1,6,11,11,16,12,0,5,1,20,16,0,9,5,10,10,15,20,18],[8,4,11,18,3,6,13,11,4,11,20,6,4,11,11,20,6,10,18,4,11]] : List (List ℕ)).getD i.val []).getD j.val 0 : ℕ) : ZMod (3 * 7)), fun (j : ZMod (3 * 7)) => ((([13,7,16,18,0,4,6,19,10,12,14,2,15,17,1,3,5,8,9,11,20] : List ℕ).getD j.val 0 : ℕ) : ZMod (3 * 7)), ?_, ?_⟩
    · unfold IsDiffMatrix
      set_option maxRecDepth 100000 in
      decide +kernel
    · unfold IsAdder withAdder
      unfold IsDiffMatrix
      set_option maxRecDepth 100000 in
      decide +kernel
  · refine ⟨fun i (j : ZMod (3 * 11)) => (((([[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32],[0,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[0,20,7,27,22,26,13,8,31,7,27,14,1,21,8,28,12,21,5,25,12,32,19,6,26,2,25,20,7,11,6,26,13],[9,31,20,9,21,12,21,31,12,1,23,12,1,23,12,1,24,13,23,12,1,23,12,1,23,12,9,21,23,32,9,31,20]] : List (List ℕ)).getD i.val []).getD j.val 0 : ℕ) : ZMod (3 * 11)), fun (j : ZMod (3 * 11)) => ((([24,26,28,30,12,17,32,16,23,3,5,7,9,11,13,15,8,21,27,29,31,0,2,4,6,19,10,25,14,1,18,20,22] : List ℕ).getD j.val 0 : ℕ) : ZMod (3 * 11)), ?_, ?_⟩
    · unfold IsDiffMatrix
      set_option maxRecDepth 100000 in
      decide +kernel
    · unfold IsAdder withAdder
      unfold IsDiffMatrix
      set_option maxRecDepth 100000 in
      decide +kernel
  · refine ⟨fun i (j : ZMod (3 * 13)) => (((([[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38],[0,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[0,6,4,15,26,37,9,20,23,34,6,17,28,21,3,14,25,36,8,1,38,31,3,14,25,36,18,11,22,33,5,16,19,30,2,13,24,35,33],[14,7,20,33,7,20,33,6,12,25,38,12,25,20,7,20,33,7,20,38,12,7,20,33,7,20,20,38,12,25,38,12,19,33,7,20,33,7,20]] : List (List ℕ)).getD i.val []).getD j.val 0 : ℕ) : ZMod (3 * 13)), fun (j : ZMod (3 * 13)) => ((([25,13,28,30,32,34,36,0,4,6,8,10,12,37,16,18,20,22,24,26,2,27,29,31,33,35,1,3,5,7,9,11,14,15,17,19,21,23,38] : List ℕ).getD j.val 0 : ℕ) : ZMod (3 * 13)), ?_, ?_⟩
    · unfold IsDiffMatrix
      set_option maxRecDepth 100000 in
      decide +kernel
    · unfold IsAdder withAdder
      unfold IsDiffMatrix
      set_option maxRecDepth 100000 in
      decide +kernel


