-- Prove2me | solution 1 for fbWave_rot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:37:29.019135+00:00
-- url     : https://prove2.me/submissions/86416dc6-0d4f-4664-be3b-b9845542ee2c

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_8b.hex_20.Thm_fourier_coe_two_pi
public import Theorems.hex_e6.hex_ff.Thm_fourier_add_pt
public import Theorems.hex_75.hex_51.Thm_herglotzDir_apply
public import Theorems.hex_8b.hex_eb.Thm_herglotzWave_eq_integral
public import Theorems.hex_8d.hex_84.Thm_herglotzPhase_rot

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (k : ℝ) (n : ℤ) (z : ℂ) (θ : ℝ) :
    fbWave k n (cexp (θ * I) * z) = cexp (n * θ * I) * fbWave k n z := by
  simp only [fbWave, herglotzWave_eq_integral, herglotzDir_apply, herglotzPhase_rot]
  have h : ∀ x : AddCircle (2 * π), fourier n x * cexp (herglotzPhase k z (x - θ)) =
      cexp (n * θ * I) * (fourier n (x - (θ : AddCircle (2 * π))) *
        cexp (herglotzPhase k z (x - θ))) := by
    intro x
    have hx : fourier n x =
        fourier n ((x - (θ : AddCircle (2 * π))) + (θ : AddCircle (2 * π))) := by
      rw [sub_add_cancel]
    rw [hx, fourier_add_pt, fourier_coe_two_pi]
    ring
  simp_rw [h]
  rw [integral_const_mul]
  congr 1
  exact integral_sub_right_eq_self (fun x => fourier n x * cexp (herglotzPhase k z x)) _
