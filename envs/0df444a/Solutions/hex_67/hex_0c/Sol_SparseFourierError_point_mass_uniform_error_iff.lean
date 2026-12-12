-- Prove2me | solution 1 for SparseFourierError.point_mass_uniform_error_iff
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T19:06:21.662082+00:00
-- url     : https://prove2.me/submissions/9f611e99-d3c6-4dfe-9b02-9ab71367522c

import Mathlib

open scoped BigOperators

namespace SparseFourierError

variable {n : ℕ} [NeZero n]

private theorem norm_stdAddChar (x : ZMod n) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private theorem dft_single (a k : ZMod n) (c : ℂ) :
    ZMod.dft (Pi.single a c) k = ZMod.stdAddChar (-(a * k)) * c := by
  classical
  simp [ZMod.dft_apply, Pi.single_apply, smul_eq_mul, mul_ite, eq_comm]

private theorem invDFT_single (a k : ZMod n) (c : ℂ) :
    ZMod.dft.symm (Pi.single k c) a = (n : ℂ)⁻¹ * (ZMod.stdAddChar (k * a) * c) := by
  classical
  simp [ZMod.invDFT_apply, Pi.single_apply, smul_eq_mul, mul_ite, eq_comm]

/-- A function with a vanishing Fourier coefficient must have uniform error at least
one over the group order when approximating a unit point mass. -/
private theorem point_mass_uniform_error_lower_bound (a k : ZMod n) (f : ZMod n → ℂ) (ε : ℝ)
    (hzero : ZMod.dft f k = 0)
    (hε : ∀ j, ‖f j - (Pi.single a (1 : ℂ) : ZMod n → ℂ) j‖ ≤ ε) :
    1 / (n : ℝ) ≤ ε := by
  let e := f - Pi.single a (1 : ℂ)
  have hcoef : ‖ZMod.dft e k‖ = 1 := by
    dsimp only [e]
    rw [map_sub, Pi.sub_apply, hzero, zero_sub, norm_neg, dft_single, mul_one, norm_stdAddChar]
  have hbound : ‖ZMod.dft e k‖ ≤ (n : ℝ) * ε := by
    rw [ZMod.dft_apply]
    calc
      _ ≤ ∑ j : ZMod n, ‖ZMod.stdAddChar (-(j * k)) • e j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : ZMod n, ε := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [smul_eq_mul, norm_mul, norm_stdAddChar, one_mul, e, Pi.sub_apply] using hε j
      _ = _ := by simp [ZMod.card, nsmul_eq_mul]
  rw [hcoef] at hbound
  apply (div_le_iff₀ (show (0 : ℝ) < n by exact_mod_cast NeZero.pos n)).2
  simpa only [mul_comm] using hbound

/-- Removing a single Fourier coefficient gives an approximant attaining the bound
at every position. -/
private theorem exists_sharp_point_mass_approximant (a k : ZMod n) :
    ∃ f : ZMod n → ℂ, ZMod.dft f k = 0 ∧
      ∀ j, ‖f j - (Pi.single a (1 : ℂ) : ZMod n → ℂ) j‖ = 1 / (n : ℝ) := by
  let δ : ZMod n → ℂ := Pi.single a 1
  let c := ZMod.dft δ k
  let g := ZMod.dft.symm (Pi.single k c)
  refine ⟨δ - g, ?_, ?_⟩
  · simp [g, c]
  · intro j
    have hg : (δ - g) j - δ j = -g j := by
      simp only [Pi.sub_apply]
      abel
    have hc : ‖c‖ = 1 := by simp [c, δ, dft_single]
    rw [hg, norm_neg]
    simp [g, invDFT_single, hc, one_div]

/-- The best uniform error for approximating a point mass with a prescribed Fourier
frequency absent is exactly the reciprocal of the group order. -/
private theorem point_mass_uniform_error_iff (a k : ZMod n) (ε : ℝ) :
    (∃ f : ZMod n → ℂ, ZMod.dft f k = 0 ∧
      ∀ j, ‖f j - (Pi.single a (1 : ℂ) : ZMod n → ℂ) j‖ ≤ ε) ↔ 1 / (n : ℝ) ≤ ε := by
  constructor
  · rintro ⟨f, hzero, hε⟩
    exact point_mass_uniform_error_lower_bound a k f ε hzero hε
  · intro hε
    obtain ⟨f, hzero, herror⟩ := exists_sharp_point_mass_approximant a k
    exact ⟨f, hzero, fun j => (herror j).le.trans hε⟩

end SparseFourierError

theorem solution {n : ℕ} [NeZero n] (a k : ZMod n) (ε : ℝ) :
    (∃ f : ZMod n → ℂ, ZMod.dft f k = 0 ∧
      ∀ j, ‖f j - (Pi.single a (1 : ℂ) : ZMod n → ℂ) j‖ ≤ ε) ↔ 1 / (n : ℝ) ≤ ε :=
  SparseFourierError.point_mass_uniform_error_iff a k ε
