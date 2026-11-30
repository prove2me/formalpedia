-- Prove2me | solution 1 for Auto.aux_measurePreserving_positivityCubePairEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:13:00.909519+00:00
-- url     : https://prove2.me/submissions/7b26e144-7261-47fa-a592-a3562c8cd060

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (i : Fin (k + 1)) :
    MeasurePreserving (aux_positivityCubePairEquiv k i) volume volume := by
  let E := aux_positivityCoordinateMeasurableEquiv k i
  have hE : MeasurePreserving E (volume : Measure (RealVector (k + 1))) volume := by
    simpa [E, aux_positivityCoordinateMeasurableEquiv] using
      (volume_measurePreserving_piCongrLeft (fun _ : Fin (k + 1) => ℝ)
        (aux_positivityIndexPerm k i))
  have hpair : MeasurePreserving (Prod.map E E)
      (volume : Measure (RealVector (k + 1) × RealVector (k + 1))) volume := by
    simpa only [Measure.volume_eq_prod] using hE.prod hE
  convert hpair using 1
  funext y
  rfl
end Auto
