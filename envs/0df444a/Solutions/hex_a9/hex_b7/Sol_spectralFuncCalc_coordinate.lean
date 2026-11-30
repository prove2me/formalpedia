-- Prove2me | solution 1 for spectralFuncCalc_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T12:10:25.597591+00:00
-- url     : https://prove2.me/submissions/1534009f-a60c-4a91-9965-22a2cab850c7

import Definitions.hex_bd.hex_f3.Def_Spectral_Spectral_Existence
import Definitions.hex_64.hex_07.Def_Spectral_PVM_Unbounded
import Definitions.hex_4b.hex_38.Def_Spectral_Spectral_FuncCalc
import Theorems.hex_94.hex_2c.Thm_spectral_theorem_existence


set_option autoImplicit false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
theorem _root_.solution
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) :
    spectralFuncCalc A hA ((↑) : ℝ → ℂ)
      Complex.continuous_ofReal.measurable = A := by
  unfold spectralFuncCalc
  exact Classical.choose_spec (spectral_theorem_existence A hA)
