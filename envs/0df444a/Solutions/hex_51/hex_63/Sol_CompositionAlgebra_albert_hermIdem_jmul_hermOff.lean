-- Prove2me | solution 1 for CompositionAlgebra.albert_hermIdem_jmul_hermOff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:48:52.836089+00:00
-- url     : https://prove2.me/submissions/e11d39c6-c2c3-4d53-bccc-f59ad97bd60c

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
import Theorems.hex_bd.hex_dd.Thm_CompositionAlgebra_hermIdem_jmul_hermOff

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
open scoped Quaternion
namespace CompositionAlgebra
theorem _root_.solution (x : Octonion) :
    jmul (hermIdem (0 : Fin 3)) (hermOff (show (0 : Fin 3) ≠ 1 by decide) x)
      = (2 : ℝ)⁻¹ • hermOff (show (0 : Fin 3) ≠ 1 by decide) x :=
  hermIdem_jmul_hermOff _ x
end CompositionAlgebra
