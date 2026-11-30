-- Prove2me | solution 1 for image_mul_ofReal_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:36:45.355291+00:00
-- url     : https://prove2.me/submissions/abb1db9c-3ea4-4548-ab1e-66b3b50efe4e

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_35.hex_f9.Thm_image_mul_ofReal_setOf

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {r : ℝ} (hr : 0 < r) :
    (fun η : ℂ => (r : ℂ) * η) '' ball 0 1 = ball 0 r := by
  have h := image_mul_ofReal_setOf hr (fun t => t < 1)
  have e1 : ball (0 : ℂ) 1 = {η | ‖η‖ < 1} := by ext; simp
  have e2 : ball (0 : ℂ) r = {z | ‖z‖ / r < 1} := by ext; simp [div_lt_one hr]
  rw [e1, e2, h]
