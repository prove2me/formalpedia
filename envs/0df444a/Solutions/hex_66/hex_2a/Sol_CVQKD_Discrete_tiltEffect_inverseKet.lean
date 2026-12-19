-- Prove2me | solution 1 for CVQKD.Discrete.tiltEffect_inverseKet
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:36:35.473342+00:00
-- url     : https://prove2.me/submissions/c4630c1d-a177-4e0d-83a1-e92637d537da

import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_14.hex_6f.Def_CVQKD_Discrete_InverseColumns
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Theorems.hex_02.hex_61.Thm_CVQKD_Discrete_bargmann_basis
import Theorems.hex_09.hex_a4.Thm_CVQKD_Discrete_bargmann_raisedKet
import Theorems.hex_a3.hex_21.Thm_CVQKD_Discrete_bargmann_tilt

noncomputable section

section
/-! Explicit inversion on every number ket. No inverse on the whole Hilbert
space is used. Each column is a finite sum of vectors with infinite tails. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

private theorem raiseCoeff_binomial (t : ℂ) {j k : ℕ} (h : k ≤ j) :
    conj (raiseCoeff t j k) / (rootFac k : ℂ) =
      (conj t) ^ (j - k) * (j.choose k : ℂ) / rootFac j := by
  have hf : (j.choose k : ℂ) * k.factorial * (j - k).factorial = j.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hf' : (rootFac j : ℂ) ^ 2 =
      (j.choose k : ℂ) * (rootFac k : ℂ) ^ 2 * (j - k).factorial := by
    rw [rootFac_sq_cast, rootFac_sq_cast, hf]
  rw [raiseCoeff, if_pos h, map_mul, map_div₀, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal,
    map_pow, map_natCast]
  field_simp [rootFac_ne j, rootFac_ne k]
  rw [hf']
  ring

private theorem bargmann_tilt_raised {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (z : ℂ) (k : ℕ) :
    bargmann z (tiltEffect d w g (raisedKet (-w) k)) =
      Complex.exp (-(g : ℂ)) / d * (((z + conj w) / d) ^ k / rootFac k) := by
  rw [bargmann_tilt hd, bargmann_raisedKet, ← mul_assoc, div_mul_eq_mul_div, ← Complex.exp_add]
  have hc : -(g : ℂ) + ((z + conj w) / d) * w + -w * ((z + conj w) / d) = -g := by ring
  rw [hc]

private theorem bargmann_inverse_term {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (z : ℂ)
    {j k : ℕ} (h : k ≤ j) :
    inverseWeight d w g j k * bargmann z (tiltEffect d w g (raisedKet (-w) k)) =
      (z + conj w) ^ k * (-conj w) ^ (j - k) * (j.choose k : ℂ) / rootFac j := by
  have hd' := Complex.ofReal_ne_zero.mpr hd.pos.ne'
  rw [inverseWeight, bargmann_tilt_raised hd, Complex.ofReal_exp, Complex.exp_neg]
  calc
    _ = (z + conj w) ^ k * (conj (raiseCoeff (-w) j k) / (rootFac k : ℂ)) := by
      rw [pow_succ, div_pow]
      field_simp [Complex.exp_ne_zero (g : ℂ), rootFac_ne k]
    _ = _ := by rw [raiseCoeff_binomial _ h, map_neg]; ring
end CVQKD.Discrete
end

/-! Explicit inversion on every number ket. No inverse on the whole Hilbert
space is used. Each column is a finite sum of vectors with infinite tails. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete

theorem solution {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) (j : ℕ) :
    tiltEffect d w g (inverseKet d w g j) = oneModeBasis j := by
  apply bargmann_ext
  intro z
  simp only [inverseKet, map_sum, map_smul, smul_eq_mul, bargmann_basis]
  calc
    _ = ∑ k ∈ Finset.range (j + 1), (z + conj w) ^ k * (-conj w) ^ (j - k) *
        (j.choose k : ℂ) / rootFac j := by
      apply Finset.sum_congr rfl
      intro k hk
      exact bargmann_inverse_term hd g z (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = _ := by rw [← Finset.sum_div, ← add_pow, add_neg_cancel_right]
