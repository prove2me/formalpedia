-- Prove2me | solution 1 for ColomboGeneralK2.pfCross_add_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:19:42.655756+00:00
-- url     : https://prove2.me/submissions/f34bd97b-a2a2-4a57-bfb4-7d64a21e0915

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf

set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2
theorem _root_.solution (A B C : Fin 4 → Fin 4 → R) :
    pfCross A (fun i j ↦ B i j + C i j) = pfCross A B + pfCross A C := by
  simp only [pfCross]
  ring
end ColomboGeneralK2
