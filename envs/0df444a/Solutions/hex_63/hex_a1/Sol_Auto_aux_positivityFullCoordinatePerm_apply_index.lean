-- Prove2me | solution 1 for Auto.aux_positivityFullCoordinatePerm_apply_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:12:29.498658+00:00
-- url     : https://prove2.me/submissions/fa5a8ad6-6bda-438c-82d2-349e7ee42671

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
theorem _root_.solution (n k : ℕ) (hkn : k + 1 ≤ n)
    (i : Fin (k + 1)) (x : RealVector n) (j : Fin n) :
    aux_positivityFullCoordinatePerm n k hkn i x
      (aux_positivityFullIndexPerm n k hkn i j) = x j := by
  change (Equiv.piCongrLeft (fun _ : Fin n => ℝ)
    (aux_positivityFullIndexPerm n k hkn i)) x
      (aux_positivityFullIndexPerm n k hkn i j) = x j
  exact Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ)
    (aux_positivityFullIndexPerm n k hkn i) x j
end Auto
