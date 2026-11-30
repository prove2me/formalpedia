-- Prove2me | solution 1 for Auto.aux_prismTailMap_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:09:55.072047+00:00
-- url     : https://prove2.me/submissions/1769b139-52dd-4d3b-9d40-69bd4257529e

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
theorem _root_.solution {k d : ℕ} (s : ℝ) (a : RealVector k)
    (t : RealVector d) :
    aux_prismTailMap (0 : Fin (d + 1)) s a t = t := by
  funext j
  simp [aux_prismTailMap, aux_prismFiber, eraseVector]
end Auto
