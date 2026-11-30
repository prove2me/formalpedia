-- Prove2me | solution 1 for Overlap.nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:31:06.870515+00:00
-- url     : https://prove2.me/submissions/caea04af-8843-434e-9aff-da957b63a909

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_b4.hex_cd.Def_OneMfld_Charts

set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]
namespace Overlap
theorem _root_.solution {U : Set α} {V : Set α} (h : Overlap U V) : (Nonempty U) ∧ (Nonempty V) := by
  have solution : (U ∩ V).Nonempty := h.1
  apply And.intro
  · exact Set.Nonempty.to_subtype (Set.Nonempty.left solution)
  · exact Set.Nonempty.to_subtype (Set.Nonempty.right solution)
end Overlap
