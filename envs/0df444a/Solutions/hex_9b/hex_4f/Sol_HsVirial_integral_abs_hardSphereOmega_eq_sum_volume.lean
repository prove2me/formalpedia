-- Prove2me | solution 1 for HsVirial.integral_abs_hardSphereOmega_eq_sum_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:42:45.395295+00:00
-- url     : https://prove2.me/submissions/2ccc554a-b907-4fac-80fd-12c00f17ad4a

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Theorems.hex_21.hex_8c.Thm_HsVirial_measurable_hardSphereNBCRegion
import Theorems.hex_72.hex_da.Thm_HsVirial_integrable_hardSphereNBC_indicator
import Theorems.hex_18.hex_8f.Thm_HsVirial_hardSphere_absOmega_eq_region_indicator_sum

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
    {k d : Nat} [NeZero k] :
    (∫ r : HardSphereConfiguration k d, |hardSphereOmega r|) =
      ∑ T ∈ treeUniverse (V := Fin k),
        (volume : Measure (HardSphereConfiguration k d)).real
          (nbcRegion (V := Fin k)
            (hardSphereActiveExact (k := k) (d := d)) T) := by
  have hpoint :
      (fun r : HardSphereConfiguration k d => |hardSphereOmega r|) =
        (fun r => ∑ T ∈ treeUniverse (V := Fin k),
          (nbcRegion (V := Fin k)
            (hardSphereActiveExact (k := k) (d := d)) T).indicator
            (fun _ : HardSphereConfiguration k d => (1 : ℝ)) r) := by
    funext r
    exact hardSphere_absOmega_eq_region_indicator_sum r
  rw [hpoint, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro T hT
    exact integral_indicator_one (measurable_hardSphereNBCRegion T)
  · intro T hT
    exact integrable_hardSphereNBC_indicator T
end HsVirial
