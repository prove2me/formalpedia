-- Prove2me | solution 1 for continuousOn_laplacian_of_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:08:22.011139+00:00
-- url     : https://prove2.me/submissions/63f4e319-c2d4-4658-a501-b5b78ce4f1f1

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_a1.hex_b2.Thm_laplacian_eq_fderiv_fderiv_real

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {f : ℂ → ℝ} {O : Set ℂ} (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 f O) : ContinuousOn (Laplacian.laplacian f) O := by
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ f)) O :=
    (hf.fderiv_of_isOpen hO (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hO le_rfl
  have e : Laplacian.laplacian f = fun z => fderiv ℝ (fderiv ℝ f) z 1 1 +
      fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I := by
    funext z; exact laplacian_eq_fderiv_fderiv_real f z
  rw [e]
  exact ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const)
