-- Prove2me | solution 1 for Auto.aux_N3_middle_left_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:53:43.748223+00:00
-- url     : https://prove2.me/submissions/6e2d2881-33d8-4215-a500-812da3471965

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    (∏ j, C_gaussianBumpDecay
      (((OrderedFinpartition.atomic 1).extendMiddle
        aux_faaAtomicOneIndex).extendLeft.partSize j) 5) =
      C_gaussianBumpDecay 2 5 * C_gaussianBumpDecay 1 5 := by
  unfold aux_faaAtomicOneIndex
  change (∏ j : Fin 2,
    C_gaussianBumpDecay ((Fin.cons 1 (fun _ : Fin 1 => 2) : Fin 2 → ℕ) j) 5) = _
  rw [Fin.prod_univ_two]
  norm_num
  ring
end Auto
