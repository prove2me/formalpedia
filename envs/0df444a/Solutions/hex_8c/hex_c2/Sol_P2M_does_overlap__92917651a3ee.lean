-- Prove2me | solution 1 for P2M_does_overlap__92917651a3ee
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:31:18.094808+00:00
-- url     : https://prove2.me/submissions/505f498e-7081-4fc8-9dff-d38f1c5d2bf7

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_b4.hex_cd.Def_OneMfld_Charts

set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]
theorem _root_.solution (U : Set α) (V : Set α) (hu : ¬ U ⊆ V)
  : (U \ V).Nonempty := Set.sdiff_nonempty.mpr hu
