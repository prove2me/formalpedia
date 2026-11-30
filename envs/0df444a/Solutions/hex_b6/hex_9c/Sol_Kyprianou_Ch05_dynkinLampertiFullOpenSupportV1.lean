-- Prove2me | solution 1 for Kyprianou.Ch05.dynkinLampertiFullOpenSupportV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:01:50.612917+00:00
-- url     : https://prove2.me/submissions/c91b5bb3-b0fa-4afa-a485-29a4718ea6c2

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- The Dynkin-Lamperti density gives zero mass outside the open passage strip. -/
theorem solution (alpha : Real) :
    let D := ((volume.restrict (Ioi (0 : Real))).prod
      (volume.restrict (Ioc (0 : Real) 1))).withDensity
      (fun p : Real × Real => ENNReal.ofReal (dynkinLampertiDensity alpha p.1 p.2))
    D (Ioi (0 : Real) ×ˢ Ioo (0 : Real) 1)ᶜ = 0 := by
  dsimp only
  have he : volume.restrict (Ioc (0 : Real) 1) =
      volume.restrict (Ioo (0 : Real) 1) := by
    apply Measure.restrict_congr_set
    filter_upwards [Measure.ae_ne (volume : Measure Real) (1 : Real)] with z hz
    change (z ∈ Ioc (0 : Real) 1) = (z ∈ Ioo (0 : Real) 1)
    apply propext
    constructor
    · intro h
      exact ⟨h.1,lt_of_le_of_ne h.2 hz⟩
    · exact fun h => ⟨h.1,h.2.le⟩
  rw [he,Measure.prod_restrict]
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply (measurableSet_Ioi.prod measurableSet_Ioo).compl,
    compl_inter_self,measure_empty]
