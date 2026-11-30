-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_tilde_fourier_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:11.871041+00:00
-- url     : https://prove2.me/submissions/d9941019-d791-4c0b-a1f2-7fe23084e321

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_96.hex_bb.Thm_Auto_aux_thetaPrimitive_tilde_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    Continuous (FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) := by
  have hf : Integrable (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) :=
    (aux_thetaPrimitive_tilde_integrable b).ofReal
  have hcont : ContDiff ℝ 0 (FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) := by
    apply Real.contDiff_fourier (N := (0 : ℕ∞))
    intro n hn
    have hn0 : n = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact_mod_cast hn
    subst n
    simpa using hf.norm
  exact hcont.continuous
end Auto
