-- Prove2me | solution 1 for HsVirial.hardSphere_nbc_region_disjoint_forkEvent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:41:06.50536+00:00
-- url     : https://prove2.me/submissions/72adc529-912f-4c65-8fd7-93982557ebf8

import Definitions.hex_b1.hex_fd.Def_HardSphereMeasure
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Theorems.hex_b4.hex_9e.Thm_HsVirial_hardSphere_nbc_region_excludes_fork_chord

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
    {T : Finset (Sym2 (Fin k))} {a b c : Fin k}
    (hf : hardSphereFork T a b c) :
    Disjoint
      (nbcRegion (V := Fin k)
        (hardSphereActiveExact (k := k) (d := 3)) T)
      (hardSphereForkEvent T a b c) := by
  rw [Set.disjoint_left]
  intro r hrN hrF
  exact hardSphere_nbc_region_excludes_fork_chord r hrN hf hrF.2
end HsVirial
