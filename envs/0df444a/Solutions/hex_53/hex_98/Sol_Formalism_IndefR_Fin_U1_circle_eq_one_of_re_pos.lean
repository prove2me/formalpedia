-- Prove2me | solution 1 for Formalism.IndefR.Fin.U1.circle_eq_one_of_re_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:21:17.625159+00:00
-- url     : https://prove2.me/submissions/96d9cb81-a662-4ee3-9908-b398bcb58377

import Definitions.hex_eb.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSplitIdem
import Definitions.hex_2c.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CircleEqOneOfRePos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
namespace Formalism.IndefR.Fin.U1
theorem _root_.solution (z : Circle) (h : ∀ n : ℕ, 0 < ((z ^ n : Circle) : ℂ).re) : z = 1 := by
  set θ := Complex.arg (z : ℂ) with hθ
  have hz : (z : ℂ) = Complex.exp (θ * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at this
    exact this.symm
  have hre : ∀ n : ℕ, ((z ^ n : Circle) : ℂ).re = Real.cos (n * θ) := by
    intro n
    rw [Circle.coe_pow, hz, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  by_cases h0 : θ = 0
  · apply Circle.ext
    rw [hz, h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, Circle.coe_one]
  · exfalso
    set t := |θ| with ht
    have ht0 : 0 < t := abs_pos.mpr h0
    have htpi : t ≤ Real.pi := Complex.abs_arg_le_pi _
    set n := ⌈Real.pi / (2 * t)⌉₊ with hn
    have h1 : Real.pi / 2 ≤ n * t := by
      have := Nat.le_ceil (Real.pi / (2 * t))
      rw [← hn] at this
      have e : Real.pi / 2 = Real.pi / (2 * t) * t := by field_simp
      rw [e]; exact mul_le_mul_of_nonneg_right this ht0.le
    have h2 : (n : ℝ) * t < Real.pi / 2 + t := by
      have := Nat.ceil_lt_add_one (div_nonneg Real.pi_pos.le (by positivity : (0 : ℝ) ≤ 2 * t))
      rw [← hn] at this
      have e : Real.pi / 2 + t = (Real.pi / (2 * t) + 1) * t := by field_simp
      rw [e]; exact mul_lt_mul_of_pos_right this ht0
    have hc : Real.cos (n * θ) = Real.cos (n * t) := by
      rw [← Real.cos_abs (n * θ), abs_mul, Nat.abs_cast]
    have := h n
    rw [hre, hc] at this
    have := Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)
    linarith
end Formalism.IndefR.Fin.U1
