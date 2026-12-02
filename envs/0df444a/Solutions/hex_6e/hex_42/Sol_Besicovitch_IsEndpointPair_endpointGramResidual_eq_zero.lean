-- Prove2me | solution 1 for Besicovitch.IsEndpointPair.endpointGramResidual_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:57:51.514406+00:00
-- url     : https://prove2.me/submissions/171817c0-e24d-4b02-a27f-e7a7c055a6b4

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
namespace IsEndpointPair
theorem _root_.solution {c B : ℝ}
    (h : IsEndpointPair c B) : endpointGramResidual c B = 0 := by
  have hg := h.2.2.2.2.2.1
  change endpointGramResidual c B = 0
  exact sub_eq_zero.mpr hg
end IsEndpointPair
end Besicovitch
