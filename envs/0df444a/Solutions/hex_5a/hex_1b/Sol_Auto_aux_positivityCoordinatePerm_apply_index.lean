-- Prove2me | solution 1 for Auto.aux_positivityCoordinatePerm_apply_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:31:13.212399+00:00
-- url     : https://prove2.me/submissions/c430bcde-a0eb-4da9-beab-543ee332ec5a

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
theorem _root_.solution (k : ℕ) (i : Fin (k + 1))
    (x : RealVector (k + 1)) (j : Fin (k + 1)) :
    aux_positivityCoordinatePerm k i x (aux_positivityIndexPerm k i j) = x j := by
  change (Equiv.piCongrLeft (fun _ : Fin (k + 1) => ℝ)
    (aux_positivityIndexPerm k i) x) (aux_positivityIndexPerm k i j) = x j
  exact Equiv.piCongrLeft_apply_apply (fun _ : Fin (k + 1) => ℝ)
    (aux_positivityIndexPerm k i) x j
end Auto
