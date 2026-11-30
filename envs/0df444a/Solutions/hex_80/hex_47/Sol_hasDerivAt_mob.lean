-- Prove2me | solution 1 for hasDerivAt_mob
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:15:12.746925+00:00
-- url     : https://prove2.me/submissions/cc7026ec-abc3-447c-b8e6-fa5efa8a4388

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_8f.hex_b3.Thm_mob_denom_ne_zero

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric
theorem _root_.solution {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (mob a) ((1 - (starRingEnd ℂ) a * a) / (1 - (starRingEnd ℂ) a * z) ^ 2) z := by
  have hd := mob_denom_ne_zero ha hz
  have h1 : HasDerivAt (fun w => w - a) 1 z := (hasDerivAt_id z).sub_const a
  have h2 : HasDerivAt (fun w => 1 - (starRingEnd ℂ) a * w) (-(starRingEnd ℂ) a) z := by
    simpa using ((hasDerivAt_id z).const_mul ((starRingEnd ℂ) a)).const_sub 1
  have h := h1.div h2 hd
  change HasDerivAt ((fun w => w - a) / fun w => 1 - (starRingEnd ℂ) a * w)
    ((1 - (starRingEnd ℂ) a * a) / (1 - (starRingEnd ℂ) a * z) ^ 2) z
  refine (fun {f d₁ d₂ x} (e : d₁ = d₂) (h : HasDerivAt f d₂ x) =>
    (by subst e; exact h : HasDerivAt f d₁ x)) ?_ h
  field_simp
  ring
