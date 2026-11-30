-- Prove2me | solution 1 for ColomboGeneralK2.wedgeEntry_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:44:07.977917+00:00
-- url     : https://prove2.me/submissions/a516b0e5-5eab-468c-8a02-559cfe43b350

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf

set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]
variable {I : Type*}
namespace ColomboGeneralK2
theorem _root_.solution (Z : I → Fin 4 → Fin 2 → R) (t : I) (i j : Fin 4) :
    wedgeEntry Z t j i = -wedgeEntry Z t i j := by
  simp only [wedgeEntry]
  ring
end ColomboGeneralK2
