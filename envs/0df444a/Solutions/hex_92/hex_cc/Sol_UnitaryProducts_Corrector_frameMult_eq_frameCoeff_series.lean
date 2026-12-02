-- Prove2me | solution 1 for UnitaryProducts.Corrector.frameMult_eq_frameCoeff_series
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:28:57.669805+00:00
-- url     : https://prove2.me/submissions/9ee59cd3-cca5-45b1-a440-5e7bf77df2b0

module
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_91.hex_d2.Def_UnitaryProducts_Corrector_PartialFractionMultiplier
public import Theorems.hex_93.hex_53.Thm_UnitaryProducts_Corrector_frameBound_zero
public import Theorems.hex_3f.hex_b0.Thm_UnitaryProducts_Corrector_frameCoeff_series_eq_cot


set_option autoImplicit true
@[expose] public section
public section
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) :
    frameMult x = ∑' n : ℕ, frameCoeff n * x ^ n := by
  by_cases hx0 : x = 0
  · subst x
    rw [frameMult, if_pos rfl]
    simpa only [frameBound] using frameBound_zero.symm
  · rw [frameMult, if_neg hx0, frameCoeff_series_eq_cot hx0 hx]
end UnitaryProducts.Corrector
