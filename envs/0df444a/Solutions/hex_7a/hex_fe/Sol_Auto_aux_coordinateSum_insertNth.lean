-- Prove2me | solution 1 for Auto.aux_coordinateSum_insertNth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:37:02.740134+00:00
-- url     : https://prove2.me/submissions/44240c87-eceb-4871-b0d2-9b338c98918d

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) (j : Fin (d + 1))
    (r : RealVector d) (q : ℝ) :
    coordinateSum (j.insertNth q r) = q + coordinateSum r := by
  unfold coordinateSum
  rw [Fin.sum_univ_succAbove]
  rw [Fin.insertNth_apply_same]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (d + 1) => ℝ) j q r a
end Auto
