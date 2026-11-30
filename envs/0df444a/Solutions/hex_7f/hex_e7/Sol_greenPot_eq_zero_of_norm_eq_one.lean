-- Prove2me | solution 1 for greenPot_eq_zero_of_norm_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:42.882289+00:00
-- url     : https://prove2.me/submissions/b722a20c-e166-469b-a829-6a405603639c

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_73.hex_94.Thm_reflPot_eq_of_ne
public import Theorems.hex_01.hex_b2.Thm_conj_inv_eq_self

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}
theorem _root_.solution (hf : BddSupp F M ρ) {w : ℂ} (hw : ‖w‖ = 1) :
    greenPot F w = 0 := by
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw
  unfold greenPot
  rw [reflPot_eq_of_ne hf hw0, conj_inv_eq_self hw, hw]
  simp
