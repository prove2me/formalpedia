-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.entranceEqualsShiftedHitting
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:49:28.504507+00:00
-- url     : https://prove2.me/submissions/2c228c0d-e320-44c2-95dc-b6d2af5f4203


import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Chapter 6 first entrance and Chapter 3 strictly positive first hitting agree definitionally for the shifted path. -/
theorem solution
    {Ω : Type} (X : NNReal → Ω → ℝ) (x : ℝ) (B : Set ℝ) (w : Ω) :
    Kyprianou.Ch06.firstEntranceTime X x B w =
      Kyprianou.Ch03.firstHittingTime (fun t w => x + X t w) B w := by
  rfl
