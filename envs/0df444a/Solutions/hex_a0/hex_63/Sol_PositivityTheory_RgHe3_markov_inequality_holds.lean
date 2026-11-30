-- Prove2me | solution 1 for PositivityTheory.RgHe3.markov_inequality_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:50:57.482131+00:00
-- url     : https://prove2.me/submissions/8b8676b1-05ab-493f-87eb-0e3d8205c04e

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_66.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_MarkovInequality_MarkovInequalityHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
namespace PositivityTheory.RgHe3
theorem _root_.solution : Markov := by
  intro M _ _ u Z R hu hR hZ hpos x hx
  have e : ∀ (r : ℝ) (y : M), r • y = (r : ℂ) • y := fun r y =>
    (RCLike.real_smul_eq_coe_smul (K := ℂ) r y)
  have hv : u x ∈ Z := hZ x hx
  have hw : u (u x) ∈ Z := hZ _ hv
  have h1 := hpos (x - (R⁻¹ : ℂ) • u x) (Z.sub_mem hx (Z.smul_mem _ hv))
  have h2 := hpos (u x - (R⁻¹ : ℂ) • u (u x)) (Z.sub_mem hv (Z.smul_mem _ hw))
  simp only [e, map_add, map_sub, map_smul, add_sub_cancel_left, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, ← Complex.ofReal_inv] at h1 h2 ⊢
  rw [hu (u x) x, hu (u (u x)) x, ← hu (u x) (u x)] at *
  rw [hu (u (u x)) (u x)] at h2
  generalize (⟪u x, x⟫_ℂ).re = p at *
  generalize (⟪u x, u x⟫_ℂ).re = a at *
  generalize (⟪u (u x), u x⟫_ℂ).re = q at *
  generalize (⟪u (u x), u (u x)⟫_ℂ).re = b at *
  generalize (⟪u (u (u x)), u (u x)⟫_ℂ).re = r at *
  have hR0 : R ≠ 0 := hR.ne'
  rw [le_div_iff₀ (by positivity)]
  have hs : R⁻¹ * R = 1 := inv_mul_cancel₀ hR0
  have hc : (R ^ 2)⁻¹ = R⁻¹ ^ 2 := (inv_pow R 2).symm
  rw [hc]
  have key : p + R⁻¹ ^ 2 * q + R⁻¹ ^ 2 * (q + R⁻¹ ^ 2 * r)
      - (R⁻¹ ^ 2 * a + R⁻¹ ^ 2 * (R⁻¹ ^ 2 * b)) * (2 * R)
      = (p - R⁻¹ * a - R⁻¹ * (a - R⁻¹ * q))
        + R⁻¹ ^ 2 * (q - R⁻¹ * b - R⁻¹ * (b - R⁻¹ * r)) := by
    linear_combination (-(2 * R⁻¹ * a + 2 * R⁻¹ ^ 3 * b)) * hs
  nlinarith [mul_nonneg (sq_nonneg R⁻¹) h2]
end PositivityTheory.RgHe3
