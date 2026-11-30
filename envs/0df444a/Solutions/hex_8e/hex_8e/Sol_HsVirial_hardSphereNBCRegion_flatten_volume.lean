-- Prove2me | solution 1 for HsVirial.hardSphereNBCRegion_flatten_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:39:10.496738+00:00
-- url     : https://prove2.me/submissions/44fc283d-2274-4e94-b23f-c545b61b1a5d

import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_b1.hex_fd.Def_HardSphereMeasure
import Theorems.hex_70.hex_9c.Thm_HsVirial_measurePreserving_hardSphereFlattenEquiv
import Theorems.hex_d3.hex_f2.Thm_HsVirial_measure_image_eq_of_measurePreserving
import Theorems.hex_21.hex_8c.Thm_HsVirial_measurable_hardSphereNBCRegion


set_option autoImplicit true
open HsVirial
open Set
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    {k d : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) :
    (volume : Measure (EuclideanSpace ℝ (Fin ((k - 1) * d))))
        (hardSphereFlattenEquiv k d ''
          nbcRegion (V := Fin k)
            (hardSphereActiveExact (k := k) (d := d)) T) =
      (volume : Measure (HardSphereConfiguration k d))
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := d)) T) := by
  exact measure_image_eq_of_measurePreserving
    (hardSphereFlattenEquiv k d)
    (measurePreserving_hardSphereFlattenEquiv k d)
    (measurable_hardSphereNBCRegion T)
end HsVirial
