-- Prove2me | solution 1 for Octonion.finrank_eq_eight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:37:03.88878+00:00
-- url     : https://prove2.me/submissions/1b5b978c-c239-48e2-bafd-5cbc1c6a3743

import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Definitions.hex_bc.hex_59.Def_CompositionAlgebras_OctonionModule

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
namespace Octonion
theorem _root_.solution : Module.finrank ℝ Octonion = 8 := by
  rw [coordsEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
end Octonion
