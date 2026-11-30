-- Prove2me | solution 1 for polar_mapsTo
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:04:58.625832+00:00
-- url     : https://prove2.me/submissions/f68412ee-c1ad-4e82-909f-a344e470386f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}

theorem solution {R ρ δ : ℝ} (h0 : 0 < ρ - δ) (h1 : ρ + δ < R) :
    MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * cexp (p.2 * I)) (Icc (ρ - δ) (ρ + δ) ×ˢ Icc 0 (2 * π))
      (ball (0 : ℂ) R) := by
  rintro ⟨r, θ⟩ ⟨⟨hr1, hr2⟩, _⟩
  simp only [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (by linarith)]
  linarith
