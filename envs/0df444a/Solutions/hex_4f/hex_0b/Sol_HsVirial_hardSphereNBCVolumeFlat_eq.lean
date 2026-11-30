-- Prove2me | solution 1 for HsVirial.hardSphereNBCVolumeFlat_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:39:48.327851+00:00
-- url     : https://prove2.me/submissions/844759ee-617a-4acd-8411-fcece3ee0c83

import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_b1.hex_fd.Def_HardSphereMeasure
import Theorems.hex_8e.hex_8e.Thm_HsVirial_hardSphereNBCRegion_flatten_volume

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
    hardSphereNBCVolumeFlat (k := k) (d := d) T =
    hardSphereNBCVolume (k := k) (d := d) T := by
  unfold hardSphereNBCVolumeFlat hardSphereNBCVolume
  exact congrArg ENNReal.toReal (hardSphereNBCRegion_flatten_volume T)
end HsVirial
