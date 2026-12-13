-- Prove2me | solution 1 for ElliottHalberstam.norm_logPowCpow_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:12:48.283481+00:00
-- url     : https://prove2.me/submissions/6ad38211-1c23-4440-9d53-982da2d1c41b

import Mathlib
import Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds

section
open Finset

namespace ElliottHalberstam

section Periodic

variable {q : ℕ} [NeZero q]

end Periodic

theorem hasDerivAt_logPowCpow (j : ℕ) (s : ℂ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (logPowCpow j s)
      ((j : ℂ) * ((Real.log u : ℝ) : ℂ) ^ (j - 1) * ((u⁻¹ : ℝ) : ℂ) * (u : ℂ) ^ (-s)
        + ((Real.log u : ℝ) : ℂ) ^ j * (-s * (u : ℂ) ^ (-s - 1))) u := by
  have h1 : HasDerivAt (fun y : ℝ ↦ ((Real.log y : ℝ) : ℂ) ^ j)
      ((j : ℂ) * ((Real.log u : ℝ) : ℂ) ^ (j - 1) * ((u⁻¹ : ℝ) : ℂ)) u :=
    ((Real.hasDerivAt_log hu.ne').ofReal_comp).pow j
  have h2 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (-s * (u : ℂ) ^ (-s - 1)) u := by
    have h := ((hasDerivAt_id (u : ℂ)).cpow_const (c := -s)
      (Or.inl (by simpa using hu))).comp_ofReal
    simpa using h
  exact h1.mul h2

/-- `log u ≤ 2 + log n` for `u ≤ n + 1`. -/
theorem log_le_two_add_log {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ n + 1) :
    Real.log u ≤ 2 + Real.log n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.log u ≤ Real.log (Real.exp 1 * n) := by
    refine Real.log_le_log hu0 (hu.trans ?_)
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp] at h1
  linarith

section Main

variable {q : ℕ} [NeZero q]

end Main

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
theorem solution (j : ℕ) {s : ℂ} (hs : 1 ≤ s.re) {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hx : x ∈ Set.Icc (n : ℝ) (n + 1)) (hy : y ∈ Set.Icc (n : ℝ) (n + 1)) :
    ‖logPowCpow j s y - logPowCpow j s x‖
      ≤ (j + ‖s‖) * (2 + Real.log n) ^ j / (n : ℝ) ^ 2 * ‖y - x‖ := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set ℓ : ℝ := 2 + Real.log n with hℓ
  have hℓ1 : 1 ≤ ℓ := by have := Real.log_nonneg hn1; rw [hℓ]; linarith
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := logPowCpow j s) (s := Set.Icc (n : ℝ) (n + 1))
    (C := (j + ‖s‖) * ℓ ^ j / (n : ℝ) ^ 2)
    (fun u hu ↦ (hasDerivAt_logPowCpow j s (hn0.trans_le hu.1)).hasDerivWithinAt) ?_
    (convex_Icc _ _) hx hy
  · exact key
  · intro u hu
    have hu1 : 1 ≤ u := hn1.trans hu.1
    have hu0 : 0 < u := by linarith
    have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hlog : Real.log u ≤ ℓ := log_le_two_add_log hn hu0 hu.2
    have hpow : ∀ k ≤ j, ‖((Real.log u : ℝ) : ℂ) ^ k‖ ≤ ℓ ^ j := by
      intro k hk
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0]
      exact (pow_le_pow_left₀ hlog0 hlog k).trans (pow_le_pow_right₀ hℓ1 hk)
    have hinv : u⁻¹ ≤ (n : ℝ)⁻¹ := inv_anti₀ hn0 hu.1
    have hinv0 : 0 < u⁻¹ := inv_pos.2 hu0
    have hc1 : ‖(u : ℂ) ^ (-s)‖ ≤ u⁻¹ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have hc2 : ‖(u : ℂ) ^ (-s - 1)‖ ≤ u⁻¹ * u⁻¹ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      have : u⁻¹ * u⁻¹ = u ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.rpow_add hu0, Real.rpow_neg_one]
      rw [this]
      refine Real.rpow_le_rpow_of_exponent_le hu1 ?_
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith
    have hsq : u⁻¹ * u⁻¹ ≤ 1 / (n : ℝ) ^ 2 := by
      have := mul_le_mul hinv hinv hinv0.le (inv_pos.2 hn0).le
      calc u⁻¹ * u⁻¹ ≤ (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := this
        _ = 1 / (n : ℝ) ^ 2 := by field_simp
    have hℓj : 0 ≤ ℓ ^ j := by positivity
    have t1 : ‖(j : ℂ) * ((Real.log u : ℝ) : ℂ) ^ (j - 1) * ((u⁻¹ : ℝ) : ℂ) * (u : ℂ) ^ (-s)‖
        ≤ j * ℓ ^ j * (u⁻¹ * u⁻¹) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hinv0, mul_assoc, mul_assoc, mul_assoc (j : ℝ) (ℓ ^ j)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) j)
      exact mul_le_mul (hpow _ (Nat.sub_le j 1)) (mul_le_mul_of_nonneg_left hc1 hinv0.le)
        (by positivity) hℓj
    have t2 : ‖((Real.log u : ℝ) : ℂ) ^ j * (-s * (u : ℂ) ^ (-s - 1))‖
        ≤ ‖s‖ * ℓ ^ j * (u⁻¹ * u⁻¹) := by
      rw [norm_mul, norm_mul, norm_neg]
      calc ‖((Real.log u : ℝ) : ℂ) ^ j‖ * (‖s‖ * ‖(u : ℂ) ^ (-s - 1)‖)
          ≤ ℓ ^ j * (‖s‖ * (u⁻¹ * u⁻¹)) :=
            mul_le_mul (hpow j le_rfl) (mul_le_mul_of_nonneg_left hc2 (norm_nonneg _))
              (by positivity) hℓj
        _ = ‖s‖ * ℓ ^ j * (u⁻¹ * u⁻¹) := by ring
    calc _ ≤ j * ℓ ^ j * (u⁻¹ * u⁻¹) + ‖s‖ * ℓ ^ j * (u⁻¹ * u⁻¹) :=
          (norm_add_le _ _).trans (add_le_add t1 t2)
      _ = (j + ‖s‖) * ℓ ^ j * (u⁻¹ * u⁻¹) := by ring
      _ ≤ (j + ‖s‖) * ℓ ^ j * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (j + ‖s‖) * ℓ ^ j / (n : ℝ) ^ 2 := by ring
