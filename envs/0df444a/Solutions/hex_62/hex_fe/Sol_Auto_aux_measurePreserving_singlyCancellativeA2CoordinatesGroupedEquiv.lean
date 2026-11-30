-- Prove2me | solution 1 for Auto.aux_measurePreserving_singlyCancellativeA2CoordinatesGroupedEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:59:53.654645+00:00
-- url     : https://prove2.me/submissions/9b7a0fe4-1cb3-4c1a-a89d-f53131c711b2

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_6e.hex_17.Thm_Auto_aux_measurePreserving_singlyCancellativeA2CoordinatesGrouped
public import Theorems.hex_f7.hex_0c.Thm_Auto_aux_singlyCancellativeA2CoordinatesGroupedEquiv_coe

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k d : ℕ) :
    MeasurePreserving (aux_singlyCancellativeA2CoordinatesGroupedEquiv k d) volume volume := by
  rw [aux_singlyCancellativeA2CoordinatesGroupedEquiv_coe]
  exact aux_measurePreserving_singlyCancellativeA2CoordinatesGrouped k d
end Auto
