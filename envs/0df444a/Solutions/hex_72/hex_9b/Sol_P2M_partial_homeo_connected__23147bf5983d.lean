-- Prove2me | solution 1 for P2M_partial_homeo_connected__23147bf5983d
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:34:45.620947+00:00
-- url     : https://prove2.me/submissions/13fdd0af-b3f1-4f02-b422-f65fe21596ca

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Theorems.hex_61.hex_79.Thm_partial_homeo_connected

set_option autoImplicit true

theorem _root_.solution {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (h : OpenPartialHomeomorph X Y) (conn : IsConnected h.target) : (IsConnected h.source) := by
  have hst : h.symm.source = h.target := rfl
  have hts : h.symm.target = h.source := rfl
  have conn' : IsConnected h.symm.source := by
    rw [hst]
    exact conn
  have h'' := partial_homeo_connected h.symm conn'
  rw [←hts]
  exact h''
