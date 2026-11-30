-- Prove2me | solution 1 for Auto.aux_leftBumpOne_averageLp_enorm_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:37:25.76252+00:00
-- url     : https://prove2.me/submissions/4c758975-7df9-4a94-b141-439e92d39e1d

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_03.hex_3c.Thm_Auto_aux_twistedAverage_memLp


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (phi : SchwartzMap ℝ ℝ) (f : ReductionNormalizedTuple n) (s t : ℝ) :
    (‖aux_leftBumpOne_averageLp hn phi f s -
        aux_leftBumpOne_averageLp hn phi f t‖₊ : ℝ≥0∞) =
      eLpNorm
        (fun x ↦ twistedAverageAtScale s (fun u ↦ phi u) (fun i y ↦ f.1 i y) x -
          twistedAverageAtScale t (fun u ↦ phi u) (fun i y ↦ f.1 i y) x)
        2 volume := by
  let hs := aux_twistedAverage_memLp hn f.1 (aux_leftBumpOne_scaleKernel phi s)
    (aux_leftBumpOne_scaleKernel_memLp phi s)
  let ht := aux_twistedAverage_memLp hn f.1 (aux_leftBumpOne_scaleKernel phi t)
    (aux_leftBumpOne_scaleKernel_memLp phi t)
  change ‖hs.toLp _ - ht.toLp _‖ₑ = _
  rw [← hs.toLp_sub ht]
  rw [Lp.enorm_toLp]
  rfl
end Auto
