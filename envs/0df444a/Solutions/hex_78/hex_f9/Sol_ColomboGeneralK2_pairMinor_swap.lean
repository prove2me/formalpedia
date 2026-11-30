-- Prove2me | solution 1 for ColomboGeneralK2.pairMinor_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:44:22.756805+00:00
-- url     : https://prove2.me/submissions/7149dc59-468f-4d12-88d2-4655665d9d51

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf

set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]
variable {I : Type*}
namespace ColomboGeneralK2
theorem _root_.solution (Z : I → Fin 4 → Fin 2 → R) (t u : I) :
    pairMinor Z u t = pairMinor Z t u := by
  simp only [pairMinor]
  ring
end ColomboGeneralK2
