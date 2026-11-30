-- Prove2me | solution 1 for CompositionAlgebra.IsCompSubalgebra.mul_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:19:51.418881+00:00
-- url     : https://prove2.me/submissions/87ade462-8617-4d5b-a2ce-c46019317db5

import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Theorems.hex_62.hex_18.Thm_CompositionAlgebra_IsCompSubalgebra_unit_comm
import Theorems.hex_80.hex_62.Thm_CompositionAlgebra_IsCompSubalgebra_unit_mul_left
import Theorems.hex_f7.hex_13.Thm_CompositionAlgebra_cstar_mul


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
namespace CompositionAlgebra.IsCompSubalgebra
theorem _root_.solution {a : C} (ha : a ∈ A) {b : C} (hb : b ∈ A) :
    a * (b * u) = (b * a) * u := by
  rw [hA.unit_comm hu hb, ← hA.unit_mul_left hu ha (cstar b), ← cstar_mul,
    ← hA.unit_comm hu (hA.mul_mem hb ha)]
end CompositionAlgebra.IsCompSubalgebra
