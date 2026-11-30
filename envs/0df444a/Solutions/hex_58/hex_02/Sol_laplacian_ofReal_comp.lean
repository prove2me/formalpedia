-- Prove2me | solution 1 for laplacian_ofReal_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:25:10.204176+00:00
-- url     : https://prove2.me/submissions/d9410634-6c8d-467d-bc2b-d06ceeee779e

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {φ : ℂ → ℝ} {z : ℂ} (h : ContDiffAt ℝ 2 φ z) :
    Laplacian.laplacian (fun x => (φ x : ℂ)) z = (Laplacian.laplacian φ z : ℂ) := by
  have := h.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  simpa [Function.comp_def] using this
