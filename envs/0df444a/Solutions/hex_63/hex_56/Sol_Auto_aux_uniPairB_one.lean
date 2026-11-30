-- Prove2me | solution 1 for Auto.aux_uniPairB_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:58:51.946962+00:00
-- url     : https://prove2.me/submissions/801132ca-a1d0-43dc-abdc-17cf400c397b

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_df.hex_83.Thm_Auto_aux_uniPairProfile_one

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ)
    (hx : x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) : aux_uniPairB x = 1 := by
  have hphase : aux_uniPairPhase x = 0 := by
    rw [aux_uniPairPhase, aux_uniPairProfile_one x hx]
    ring
  rw [aux_uniPairB, aux_uniPairBReal, hphase]
  norm_num
end Auto
