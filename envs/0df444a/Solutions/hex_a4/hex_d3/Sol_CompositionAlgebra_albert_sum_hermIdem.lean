-- Prove2me | solution 1 for CompositionAlgebra.albert_sum_hermIdem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:48:35.589425+00:00
-- url     : https://prove2.me/submissions/aea4ef2e-2991-42cd-b402-f1700b069db9

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
import Theorems.hex_e6.hex_95.Thm_CompositionAlgebra_sum_hermIdem

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
open scoped Quaternion
namespace CompositionAlgebra
theorem _root_.solution :
    ∑ i : Fin 3, (hermIdem i : HermMat (Fin 3) Octonion) = hermOne :=
  sum_hermIdem
end CompositionAlgebra
