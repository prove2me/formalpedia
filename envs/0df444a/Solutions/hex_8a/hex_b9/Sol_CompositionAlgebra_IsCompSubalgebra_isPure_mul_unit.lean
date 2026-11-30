-- Prove2me | solution 1 for CompositionAlgebra.IsCompSubalgebra.isPure_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:27.649753+00:00
-- url     : https://prove2.me/submissions/181dde7b-4f1f-4d36-b01f-d161f895bdba

import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Theorems.hex_d2.hex_28.Thm_CompositionAlgebra_IsCompSubalgebra_ip_mul_unit

set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
open CompositionAlgebra.IsCompSubalgebra
variable {A : Submodule ℝ C} (hA : IsCompSubalgebra A) {u : C}
  (hu : ∀ a ∈ A, ip u a = 0) (hnu : nf u = 1)
include hA hu
include hnu
omit hnu
omit [Nontrivial C]
namespace CompositionAlgebra.IsCompSubalgebra
theorem _root_.solution {a : C} (ha : a ∈ A) : IsPure (a * u) :=
  hA.ip_mul_unit hu ha hA.one_mem
end CompositionAlgebra.IsCompSubalgebra
