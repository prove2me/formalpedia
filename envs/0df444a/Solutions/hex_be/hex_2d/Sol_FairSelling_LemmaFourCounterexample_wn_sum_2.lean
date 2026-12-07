-- Prove2me | solution 2 for FairSelling.LemmaFourCounterexample.wn_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:16.555362+00:00
-- url     : https://prove2.me/submissions/73ee1620-f90a-4b38-9cd9-270802ffde8a

import Mathlib
import Definitions.hex_cc.hex_da.Def_RequestProject_MatchingPhase
import Definitions.hex_fa.hex_6e.Def_RequestProject_LemmaFourNecessity
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.LemmaFourCounterexample
theorem solution : ∑ g, wn g = 150 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
