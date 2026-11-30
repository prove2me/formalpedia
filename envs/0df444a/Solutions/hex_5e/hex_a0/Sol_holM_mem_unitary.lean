-- Prove2me | solution 1 for holM_mem_unitary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:02:20.686643+00:00
-- url     : https://prove2.me/submissions/f8340fa4-ef83-4e5a-b5fb-c34e2c52beca

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_b7.hex_68.Thm_holR_mem_unitary
public import Theorems.hex_f4.hex_33.Thm_holU_mem_unitary
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball
public import Theorems.hex_0f.hex_d0.Thm_seg_mem_ball

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    holH G k r * star (holR G k r) ∈ unitary (L2N →L[ℂ] L2N) :=
  mul_mem (holU_mem_unitary k isOpen_ball hG seg_mem_ball hr (circ_mem_ball hr)).2.1
    (Unitary.star_mem (holR_mem_unitary k isOpen_ball hG seg_mem_ball hr))
