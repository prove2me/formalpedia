-- Prove2me | solution 1 for diskGreen_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:41:47.642857+00:00
-- url     : https://prove2.me/submissions/20d8eda1-c059-4780-b108-1ffd5852124e

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}
theorem _root_.solution (w η : ℂ) : diskGreen w η = diskGreen η w := by
  unfold diskGreen
  have h1 : ‖1 - conj η * w‖ = ‖1 - conj w * η‖ := by
    rw [← Complex.norm_conj]; congr 1; simp [mul_comm]
  rw [h1, norm_sub_rev w η]
