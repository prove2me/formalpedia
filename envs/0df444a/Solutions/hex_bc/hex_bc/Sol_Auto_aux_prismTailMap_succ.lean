-- Prove2me | solution 1 for Auto.aux_prismTailMap_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:07:21.218915+00:00
-- url     : https://prove2.me/submissions/6fccb7de-f021-4213-82f0-f31ffc84ea77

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
theorem _root_.solution {k d : ℕ} (j : Fin (d + 1)) (s : ℝ)
    (a : RealVector k) (t : RealVector (d + 1)) :
    aux_prismTailMap (Fin.succ j) s a t =
      Fin.cons (s - coordinateSum a - coordinateSum t) (eraseVector j t) := by
  funext l
  refine Fin.cases ?_ ?_ l
  · simp [aux_prismTailMap, aux_prismFiber, eraseVector]
  · intro r
    simp [aux_prismTailMap, aux_prismFiber, eraseVector, Fin.succ_succAbove_succ]
end Auto
