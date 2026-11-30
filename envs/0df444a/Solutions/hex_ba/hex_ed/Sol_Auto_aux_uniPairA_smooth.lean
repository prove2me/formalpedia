-- Prove2me | solution 1 for Auto.aux_uniPairA_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:04:05.032811+00:00
-- url     : https://prove2.me/submissions/23323092-44be-41d5-a7f6-068d2f7adb57

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_3a.hex_13.Thm_Auto_aux_uniPairAReal_smooth

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution : ContDiff ℝ (⊤ : ℕ∞) aux_uniPairA := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun x => (aux_uniPairAReal x : ℂ))
  simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp aux_uniPairAReal_smooth
end Auto
