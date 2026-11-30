-- Prove2me | solution 2 for star_shiftAdj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:46:58.469897+00:00
-- url     : https://prove2.me/submissions/e0feec0e-049c-4d10-a4c3-25c78493fc0a

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_ef.hex_14.Thm_star_shift

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ENNReal
theorem _root_.solution : star shiftAdj = shift := by rw [← star_shift, star_star]
