-- Prove2me | solution 2 for differentiableAt_mob
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:54:16.014834+00:00
-- url     : https://prove2.me/submissions/ecc3d456-c357-4caa-9365-788d0752276e

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_80.hex_47.Thm_hasDerivAt_mob

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric
theorem _root_.solution {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (mob a) z := (hasDerivAt_mob ha hz).differentiableAt
