-- Prove2me | solution 1 for Auto.aux_measurePreserving_singlyCancellativeGlobalToOriginal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:32:34.619372+00:00
-- url     : https://prove2.me/submissions/b7e15ae9-8f58-4b58-a78d-1bd0cd37f88d

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_36.hex_1e.Thm_Auto_aux_measurePreserving_fourBlockReorder
public import Theorems.hex_8a.hex_7a.Thm_Auto_aux_measurePreserving_prismCoordinates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ)
    (hkn : k ≤ n) :
    MeasurePreserving (aux_singlyCancellativeGlobalToOriginal n k hkn) volume volume := by
  have hR : MeasurePreserving (aux_fourBlockReorder k n).symm volume volume :=
    (aux_measurePreserving_fourBlockReorder k n).symm _
  have hP : MeasurePreserving
      (Prod.map (aux_prismCoordinates n k hkn)
        (id : ℝ → ℝ)) volume volume := by
    simpa only [Measure.volume_eq_prod, id_eq] using
      (aux_measurePreserving_prismCoordinates n k hkn).prod
        (MeasurePreserving.id (volume : Measure ℝ))
  convert hP.comp hR using 1
  funext p
  rfl
end Auto
