-- Prove2me | solution 1 for SmithLCM.det_lcm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:12:54.57796+00:00
-- url     : https://prove2.me/submissions/935b4384-18f2-43f4-ac25-3b5e3f3765d3

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM
import Theorems.hex_a3.hex_7d.Thm_SmithLCM_det_lcmMat
import Theorems.hex_3d.hex_d3.Thm_SmithLCM_gLcm_spec

set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]
namespace SmithLCM
theorem _root_.solution (N : ℕ) :
    (lcmMat N).det
      = (∏ i : Fin N, (((i : ℕ) + 1 : ℕ) : ℚ))
        * (∏ i : Fin N, (((i : ℕ) + 1 : ℕ) : ℚ))
        * ∏ i : Fin N, gLcm ((i : ℕ) + 1) :=
  det_lcmMat N gLcm (fun m hm => gLcm_spec m hm)
end SmithLCM
