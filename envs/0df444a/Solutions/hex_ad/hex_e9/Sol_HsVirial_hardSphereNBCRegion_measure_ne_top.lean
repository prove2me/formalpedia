-- Prove2me | solution 1 for HsVirial.hardSphereNBCRegion_measure_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:41:03.297+00:00
-- url     : https://prove2.me/submissions/75b6ce62-dc9a-405f-8922-ad5e72aac2a2

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Theorems.hex_8f.hex_38.Thm_HsVirial_hardSphereConfiguration_mem_closedBall_of_region

set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k d : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) :
    (volume : Measure (HardSphereConfiguration k d))
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := d)) T) ≠ ∞ := by
  have hsubset : nbcRegion (V := Fin k)
        (hardSphereActiveExact (k := k) (d := d)) T ⊆
      closedBall (0 : HardSphereConfiguration k d) (k : ℝ) := by
    intro r hr
    exact hardSphereConfiguration_mem_closedBall_of_region r hr
  have hball : (volume : Measure (HardSphereConfiguration k d))
        (closedBall (0 : HardSphereConfiguration k d) (k : ℝ)) < ∞ :=
    (isCompact_closedBall (0 : HardSphereConfiguration k d) (k : ℝ)).measure_lt_top
  exact (lt_of_le_of_lt (measure_mono hsubset) hball).ne
end HsVirial
