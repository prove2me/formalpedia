-- Prove2me | solution 1 for partial_homeo_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:30:44.230515+00:00
-- url     : https://prove2.me/submissions/ff7d85a6-5ce3-4310-908e-eaf697b4f0e0

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers

set_option autoImplicit true

theorem _root_.solution {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (h : OpenPartialHomeomorph X Y) (conn : IsConnected h.source) : (IsConnected h.target) := by
  have ht : h.target = h.toFun '' h.source
  exact Eq.symm (PartialEquiv.image_source_eq_target h.toPartialEquiv)
  rw [ht]
  apply IsConnected.image conn ↑h.toPartialEquiv h.continuousOn_toFun
