-- Prove2me | solution 1 for Auto.aux_prismPoint_top_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:08:07.021472+00:00
-- url     : https://prove2.me/submissions/3c53854d-d435-4f61-ac32-4aab86ac29c2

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
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) (y : RealVector n × RealVector n)
    (x : RealVector (n - n + 1)) (h : Fin n → Fin 2) (i : Fin (n - n + 1)) :
    prismPoint (n := n) (k := n) hn le_rfl y x h i = cubeCorner y h := by
  funext j
  simp [prismPoint, concatVector, j.isLt]
end Auto
