-- Prove2me | solution 1 for HsVirial.hardSphere_forkEvent_subset_treeRegion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:11.122144+00:00
-- url     : https://prove2.me/submissions/46a4dadf-eb18-442f-a1b4-595d241e31b4

import Definitions.hex_b1.hex_fd.Def_HardSphereMeasure
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_4c.hex_4d.Def_HardSphereFork

set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))} {a b c : Fin k} :
    hardSphereForkEvent T a b c ⊆ hardSphereTreeRegion T := by
  intro r hr
  exact hr.1
end HsVirial
