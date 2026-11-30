-- Prove2me | solution 1 for ColomboGeneralK2.pairMinorSum_eq_pairDetSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:20:20.782639+00:00
-- url     : https://prove2.me/submissions/0e7c6788-b286-45f1-9a5f-8351f3b99ed3

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Theorems.hex_30.hex_63.Thm_ColomboGeneralK2_pairMinor_eq_det

set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]
variable {I : Type*}
namespace ColomboGeneralK2
theorem _root_.solution (Z : I → Fin 4 → Fin 2 → R) (w : I → R)
    (ts : List I) : pairMinorSum Z w ts = pairDetSum Z w ts := by
  induction ts with
  | nil => simp [pairMinorSum, pairDetSum]
  | cons t ts ih =>
      simp [pairMinorSum, pairDetSum, pairMinor_eq_det, ih]
end ColomboGeneralK2
