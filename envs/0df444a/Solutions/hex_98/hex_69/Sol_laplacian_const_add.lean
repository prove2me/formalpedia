-- Prove2me | solution 1 for laplacian_const_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:17.801781+00:00
-- url     : https://prove2.me/submissions/a5212c6c-7a0d-400c-b978-3a11b894b845

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
theorem _root_.solution {g : ℂ → ℝ} {w : ℂ} (c : ℝ) (hg : ContDiffAt ℝ 2 g w) :
    Laplacian.laplacian (fun x => c + g x) w = Laplacian.laplacian g w := by
  have h := (contDiffAt_const (c := c)).laplacian_add hg
  have e : (fun x => c + g x) = (fun _ => c) + g := rfl
  rw [e, h]
  simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_const_of_ne (show (2 : ℕ) ≠ 0 by norm_num)]
