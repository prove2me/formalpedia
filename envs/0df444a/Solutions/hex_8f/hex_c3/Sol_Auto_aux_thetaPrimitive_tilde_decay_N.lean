-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_tilde_decay_N
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:08.061035+00:00
-- url     : https://prove2.me/submissions/bdedb2a9-e644-4f02-a8dc-dab4dd0d83ae

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_f0.hex_04.Thm_Auto_aux_thetaPrimitive_tilde_decay_two

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (N : ℕ)
    (hN_two : 2 ≤ N) (hN_uni : N < N_uniPair) (u : ℝ) :
    |windowBasedBumpFunctions.thetaTilde b u| ≤
      C_thetaPrimitive N * bracketBump u ^ N := by
  have hN : N = 2 := by
    simp only [N_uniPair] at hN_uni
    omega
  subst N
  exact aux_thetaPrimitive_tilde_decay_two b u
end Auto
