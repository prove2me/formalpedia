-- Prove2me | solution 1 for CompositionAlgebra.hermMat_real_jordan
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:49:04.01006+00:00
-- url     : https://prove2.me/submissions/c16bab3b-ea1f-4e3c-b2ac-f5b1947f47cc

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
import Theorems.hex_8a.hex_63.Thm_CompositionAlgebra_jmul_jordan_of_assoc

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
open scoped Quaternion
namespace CompositionAlgebra
theorem _root_.solution {n : ℕ} (A B : HermMat (Fin n) ℝ) :
    jmul (jmul A B) (jmul A A) = jmul A (jmul B (jmul A A)) :=
  jmul_jordan_of_assoc A B
end CompositionAlgebra
