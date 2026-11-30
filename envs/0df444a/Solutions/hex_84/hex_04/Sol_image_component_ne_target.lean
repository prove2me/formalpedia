-- Prove2me | solution 1 for image_component_ne_target
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:26:52.165114+00:00
-- url     : https://prove2.me/submissions/ed2caf8e-e865-491a-a47f-16bd405d0d09

import Mathlib
import Definitions.hex_50.hex_63.Def_OneMfld_ClosureOverlap
import Definitions.hex_b5.hex_ad.Def_OneMfld_LocallyConnected
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Definitions.hex_56.hex_69.Def_OneMfld_Outer

set_option autoImplicit true
open Set
variable {M : Type*} [TopologicalSpace M]
set_option linter.unusedVariables false
theorem _root_.solution
    (U V : OpenPartialHomeomorph M NNReal)
    (hUV : (U.source \ V.source).Nonempty)
    {x : M} (hx : x ∈ U.source ∩ V.source) :
    U '' connectedComponentIn (U.source ∩ V.source) x ≠ U.target := by
  intro h
  obtain ⟨y, hyU, hyV⟩ := hUV
  have hWsub : connectedComponentIn (U.source ∩ V.source) x ⊆ U.source ∩ V.source :=
    connectedComponentIn_subset _ _
  have hyt : U y ∈ U '' connectedComponentIn (U.source ∩ V.source) x := by
    rw [h]
    exact U.map_source hyU
  obtain ⟨w, hwW, hwy⟩ := hyt
  have hwyeq : w = y := U.injOn (hWsub hwW).1 hyU hwy
  exact hyV (hwyeq ▸ (hWsub hwW).2)
