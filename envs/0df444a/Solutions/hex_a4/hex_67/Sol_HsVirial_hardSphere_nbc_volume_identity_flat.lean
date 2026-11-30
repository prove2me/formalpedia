-- Prove2me | solution 1 for HsVirial.hardSphere_nbc_volume_identity_flat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:46:18.379542+00:00
-- url     : https://prove2.me/submissions/86533264-f98f-4f23-bdc7-04764e509a3c

import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_b1.hex_fd.Def_HardSphereMeasure
import Theorems.hex_4f.hex_0b.Thm_HsVirial_hardSphereNBCVolumeFlat_eq
import Theorems.hex_4c.hex_74.Thm_HsVirial_hardSphere_nbc_volume_identity


set_option autoImplicit true
open HsVirial
open Set
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    {k d : Nat} (hk : 2 ≤ k) :
    let _ : NeZero k := ⟨by omega⟩
    (k.factorial : ℝ) *
        |hardSphereBk (k := k) (d := d)| =
      ∑ T ∈ treeUniverse (V := Fin k),
        hardSphereNBCVolumeFlat (k := k) (d := d) T := by
  let _ : NeZero k := ⟨by omega⟩
  calc
    (k.factorial : ℝ) *
        |hardSphereBk (k := k) (d := d)| =
      ∑ T ∈ treeUniverse (V := Fin k),
        hardSphereNBCVolume (k := k) (d := d) T :=
      hardSphere_nbc_volume_identity hk
    _ = ∑ T ∈ treeUniverse (V := Fin k),
        hardSphereNBCVolumeFlat (k := k) (d := d) T := by
      apply Finset.sum_congr rfl
      intro T hT
      exact (hardSphereNBCVolumeFlat_eq T).symm
end HsVirial
