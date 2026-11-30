-- Prove2me | solution 2 for bilin_rot_trace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:28:52.952604+00:00
-- url     : https://prove2.me/submissions/dc9c3da0-946a-485c-86dd-c64ce9663e2f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (e : ℂ) (he : ‖e‖ = 1) :
    B e e + B (e * I) (e * I) = B 1 1 + B I I := by
  have key : ∀ a b : ℝ, B (a • (1 : ℂ) + b • I) (a • (1 : ℂ) + b • I) +
      B ((-b) • (1 : ℂ) + a • I) ((-b) • (1 : ℂ) + a • I) =
        ((a ^ 2 + b ^ 2 : ℝ) : ℂ) * (B 1 1 + B I I) := by
    intro a b
    simp only [map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply]
    simp only [real_smul]
    push_cast; ring
  have h1 : e = e.re • (1 : ℂ) + e.im • I := by apply Complex.ext <;> simp
  have h2 : e * I = (-e.im) • (1 : ℂ) + e.re • I := by apply Complex.ext <;> simp
  have hn : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := Complex.sq_norm e; rw [he, Complex.normSq_apply] at this; nlinarith
  have := key e.re e.im
  rw [← h1, ← h2, hn] at this
  simpa using this
