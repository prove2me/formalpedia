-- Prove2me | solution 1 for Auto.aux_whitneyM3_cancellation_of_square_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:17:32.047951+00:00
-- url     : https://prove2.me/submissions/1e5afe4f-1a7a-4951-b74a-c9748766852d

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_12.hex_a9.Thm_Auto_aux_whitneyM3_fourierPlane_formula

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (K : RealPlane → ℝ) (p f : ℝ → ℝ)
    (hK : MemW0 K) (hp : MemW0 p) (hf : MemW0 f)
    (xi : ℝ)
    (hpeven : aux_fourierReal p (-xi) = aux_fourierReal p xi)
    (hfeven : aux_fourierReal f (-xi) = aux_fourierReal f xi)
    (hsquare : aux_fourierReal p xi ^ 2 =
      2 * aux_fourierReal f xi ^ 2 - aux_fourierPlane K (xi, -xi)) :
    aux_fourierPlane
      (fun v => K v - (2 * tensorSquare f v - tensorSquare p v)) (xi, -xi) = 0 := by
  rw [aux_whitneyM3_fourierPlane_formula K p f hK hp hf xi (-xi), hpeven, hfeven]
  rw [show aux_fourierReal f xi * aux_fourierReal f xi = aux_fourierReal f xi ^ 2 by ring,
    show aux_fourierReal p xi * aux_fourierReal p xi = aux_fourierReal p xi ^ 2 by ring,
    hsquare]
  ring
end Auto
