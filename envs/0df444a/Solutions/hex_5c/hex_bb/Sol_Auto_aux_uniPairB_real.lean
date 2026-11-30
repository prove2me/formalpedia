-- Prove2me | solution 1 for Auto.aux_uniPairB_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:58:10.097123+00:00
-- url     : https://prove2.me/submissions/d7270d24-f3a7-472e-83bc-270cb8abf376

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_2a.hex_5d.Thm_Auto_aux_uniPairPhase_mem

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) :
    ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧ aux_uniPairB x = r := by
  refine ⟨aux_uniPairBReal x, ?_, rfl⟩
  unfold aux_uniPairBReal
  have hp := aux_uniPairPhase_mem x
  constructor
  · exact sub_nonneg.mpr (Real.sin_le_one _)
  · linarith [Real.sin_nonneg_of_nonneg_of_le_pi hp.1
      (by nlinarith [hp.2, Real.pi_pos])]
end Auto
