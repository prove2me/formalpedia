-- Prove2me | solution 1 for greenPot_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:11:09.296362+00:00
-- url     : https://prove2.me/submissions/ecebcfeb-19ae-4588-b9f7-f4da7dfd4f74

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_3a.hex_6b.Thm_BddSupp_contDiff_logPot
public import Theorems.hex_08.hex_e6.Thm_reflPot_smooth
public import Theorems.hex_9d.hex_99.Thm_contDiffAt_reflPot_of_ne

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}
theorem _root_.solution (hf : BddSupp F M ρ) (hρ0 : 0 ≤ ρ) :
    ContDiff ℝ 1 (greenPot F) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  have hr : ContDiffAt ℝ 1 (reflPot F) w := by
    by_cases hw : w = 0
    · exact (reflPot_smooth hf hρ0 (by simp [hw])).1
    · exact contDiffAt_reflPot_of_ne hf hw
  exact (hr.sub hf.contDiff_logPot.contDiffAt).div_const _
