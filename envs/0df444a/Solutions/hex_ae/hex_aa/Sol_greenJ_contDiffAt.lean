-- Prove2me | solution 1 for greenJ_contDiffAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:11:56.095578+00:00
-- url     : https://prove2.me/submissions/6caf4318-87a6-44b2-9235-e88a25536cd0

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {Ψ W : ℂ → ℝ} {z : ℂ} (hΨ : ContDiffAt ℝ 2 Ψ z)
    (hW : ContDiffAt ℝ 2 W z) (v : ℂ) : ContDiffAt ℝ 1 (greenJ Ψ W v) z := by
  have hΨ1 : ContDiffAt ℝ 1 (fun y => fderiv ℝ Ψ y v) z :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hW1 : ContDiffAt ℝ 1 (fun y => fderiv ℝ W y v) z :=
    (hW.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  exact ((hΨ.of_le (by norm_num)).mul hW1).sub ((hW.of_le (by norm_num)).mul hΨ1)
