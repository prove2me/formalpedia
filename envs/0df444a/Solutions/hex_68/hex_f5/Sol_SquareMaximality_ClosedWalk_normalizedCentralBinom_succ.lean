-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.normalizedCentralBinom_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:13:21.536618+00:00
-- url     : https://prove2.me/submissions/49204b74-e3e5-45aa-8a4b-709a6e77f524

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (n : ℕ) :
    normalizedCentralBinom (n + 1) =
      ((2 * n + 1 : ℝ) / (2 * (n + 1))) * normalizedCentralBinom n := by
  have hrec : (n + 1 : ℝ) * Nat.centralBinom (n + 1) =
      (2 * (2 * n + 1) : ℝ) * Nat.centralBinom n := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold normalizedCentralBinom
  rw [pow_succ]
  field_simp
  nlinarith
end SquareMaximality.ClosedWalk
