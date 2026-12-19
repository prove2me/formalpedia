-- Prove2me | solution 1 for CVQKD.Discrete.bargmann_tilt_coherent
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:45.968892+00:00
-- url     : https://prove2.me/submissions/4092d458-b30a-40b1-95f6-8a6609d9bc7f

import Definitions.hex_9f.hex_88.Def_CVQKD_Components_ComplexGaussianIntegral
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Theorems.hex_0c.hex_c1.Thm_CVQKD_Discrete_tiltEffect_inner

noncomputable section

section
/-! The continuous heterodyne integral and its action on the full one-mode space.
The weight includes the heterodyne factor 1/π. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

private theorem tilt_integrand (d : ℝ) (w : ℂ) (g : ℝ) (z t x : ℂ) :
    (tiltDensity d w g x : ℂ) * bargmann z (oneModeCoherent x) *
      inner ℂ (oneModeCoherent x) (oneModeCoherent t) =
    (Complex.exp (-(g : ℂ) - (‖t‖ : ℂ) ^ 2 / 2) / Real.pi) *
      Complex.exp (-(d : ℂ) * (‖x‖ : ℂ) ^ 2 + (z + conj w) * x + (t + w) * conj x) := by
  rw [bargmann_coherent, oneModeCoherent_inner, tiltDensity, logTilt,
    Complex.ofReal_div, Complex.ofReal_exp, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_mul_eq_mul_div, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  have hc := Complex.add_conj (conj x * w)
  simp only [map_mul, starRingEnd_self_apply] at hc
  push_cast at hc ⊢
  rw [← hc]
  ring_nf
end CVQKD.Discrete
end

/-! The continuous heterodyne integral and its action on the full one-mode space.
The weight includes the heterodyne factor 1/π. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete

theorem solution {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (z t : ℂ) :
    bargmann z (tiltEffect d w g (oneModeCoherent t)) =
      Complex.exp (-(g : ℂ) + ((z + conj w) / d) * w) / d *
        bargmann ((z + conj w) / d) (oneModeCoherent t) := by
  rw [bargmann_apply, tiltEffect_inner hd, ← integral_const_mul]
  have h (x : ℂ) : (Real.exp (‖z‖ ^ 2 / 2) : ℂ) *
      ((tiltDensity d w g x : ℂ) * inner ℂ (oneModeCoherent (conj z)) (oneModeCoherent x) *
        inner ℂ (oneModeCoherent x) (oneModeCoherent t)) =
      (tiltDensity d w g x : ℂ) * bargmann z (oneModeCoherent x) *
        inner ℂ (oneModeCoherent x) (oneModeCoherent t) := by rw [bargmann_apply]; ring
  simp_rw [h, tilt_integrand]
  rw [integral_const_mul, integral_complexGaussian hd.pos, bargmann_coherent]
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd' := Complex.ofReal_ne_zero.mpr hd.pos.ne'
  field_simp
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring
