-- Prove2me | solution 1 for Sendov.Worigin_im
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T19:04:59.276109+00:00
-- url     : https://prove2.me/submissions/50f7c12e-af41-4a42-8da3-456b0f09405c

import Definitions.hex_de.hex_6d.Def_Sendov_Analytic_Origin
import Definitions.hex_d4.hex_bd.Def_Sendov_Analytic_Jsum
import Definitions.hex_f4.hex_47.Def_Sendov_Reduction_Setup
import Definitions.hex_12.hex_36.Def_Sendov_Analytic_OriginExact
import Theorems.hex_f3.hex_a7.Thm_Sendov_Worigin_eq

set_option autoImplicit false
open Sendov
open Complex (I)
namespace Sendov
theorem _root_.solution (n : ℕ) (a x y : ℝ) : (Worigin n a x y).im = -(a * y) := by
  rw [Worigin_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring
end Sendov
