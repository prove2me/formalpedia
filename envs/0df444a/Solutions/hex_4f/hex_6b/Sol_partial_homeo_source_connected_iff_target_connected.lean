-- Prove2me | solution 1 for partial_homeo_source_connected_iff_target_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:35:56.423793+00:00
-- url     : https://prove2.me/submissions/3d00fb4e-1ab4-451f-a795-9550fa5ec1a5

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Theorems.hex_61.hex_79.Thm_partial_homeo_connected
import Theorems.hex_72.hex_9b.Thm_P2M_partial_homeo_connected__23147bf5983d

set_option autoImplicit true

theorem _root_.solution {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (h : OpenPartialHomeomorph X Y) : IsConnected h.source ↔ IsConnected h.target := by
  constructor
  · exact fun a => partial_homeo_connected h a
  · exact fun a => partial_homeo_connected' h a
