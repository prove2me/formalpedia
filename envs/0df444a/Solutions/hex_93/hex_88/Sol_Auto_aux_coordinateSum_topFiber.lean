-- Prove2me | solution 1 for Auto.aux_coordinateSum_topFiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:08:21.321556+00:00
-- url     : https://prove2.me/submissions/1cf97b5f-78e8-4c3a-abf0-f79db2df41aa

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
theorem _root_.solution (n : ℕ) (x : RealVector (n - n + 1)) :
    coordinateSum x = x (aux_topFiberIndex n) := by
  unfold coordinateSum
  rw [Finset.sum_eq_single_of_mem (aux_topFiberIndex n) (Finset.mem_univ _)]
  intro i _ hi
  exact (hi (Fin.ext (by omega))).elim
end Auto
