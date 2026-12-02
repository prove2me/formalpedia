-- Prove2me | solution 1 for UnitaryProducts.Corrector.frameBound_center_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:27:36.957482+00:00
-- url     : https://prove2.me/submissions/6914f579-02ba-4913-bee1-dfde288c6f69

module
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Definitions.hex_b3.hex_4f.Def_UnitaryProducts_Corrector_FrameBounds
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Theorems.hex_57.hex_1c.Thm_UnitaryProducts_Corrector_frameBound_abs_eq_frameMult
public import Theorems.hex_e9.hex_ce.Thm_UnitaryProducts_Corrector_two_frameMult_sub_half_pi


set_option autoImplicit true
@[expose] public section
public section
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution : frameBound π-frameBound (π/2)/2=1/(2*π)-1/π^2 := by
  have hp : |π| < 2*π := by rw [abs_of_pos pi_pos]; linarith [pi_pos]
  have hh : |π/2| < 2*π := by rw [abs_of_pos (by positivity)]; linarith [pi_pos]
  have he := two_frameMult_sub_half_pi
  rw [← frameBound_abs_eq_frameMult hp, ← frameBound_abs_eq_frameMult hh,
    abs_of_pos pi_pos, abs_of_pos (by positivity : 0 < π/2)] at he
  rw [show (1:ℝ)/(2*π)=(1/π)/2 by ring]
  ring_nf at he ⊢
  linarith
end UnitaryProducts.Corrector
