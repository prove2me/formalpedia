-- Prove2me | solution 1 for ColomboGeneralK2.pfFour_pullback_det_list
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:23:23.016138+00:00
-- url     : https://prove2.me/submissions/701754d0-1054-4778-9b22-2e07c2dccd55

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Theorems.hex_50.hex_d4.Thm_ColomboGeneralK2_pairMinorSum_eq_pairDetSum
import Theorems.hex_27.hex_d6.Thm_ColomboGeneralK2_pfFour_pullback_list

set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]
variable {I : Type*}
namespace ColomboGeneralK2
theorem _root_.solution (Z : I → Fin 4 → Fin 2 → R) (w : I → R)
    (ts : List I) :
    pfFour (pullbackList Z w ts) = pairDetSum Z w ts := by
  rw [pfFour_pullback_list, pairMinorSum_eq_pairDetSum]
end ColomboGeneralK2
