-- Prove2me | solution 1 for ColomboGeneralK2.pfFour_pullback_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:23:59.675256+00:00
-- url     : https://prove2.me/submissions/1d95f019-cd54-4df8-b117-9bb5b730a6cb

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Theorems.hex_8e.hex_42.Thm_ColomboGeneralK2_pfFour_pullback_det_list

set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]
variable {I : Type*}
namespace ColomboGeneralK2
theorem _root_.solution {s : Nat} (Z : Fin s → Fin 4 → Fin 2 → R)
    (w : Fin s → R) :
    pfFour (pullbackList Z w (List.ofFn fun t ↦ t)) =
      pairDetSum Z w (List.ofFn fun t ↦ t) :=
  pfFour_pullback_det_list Z w _
end ColomboGeneralK2
