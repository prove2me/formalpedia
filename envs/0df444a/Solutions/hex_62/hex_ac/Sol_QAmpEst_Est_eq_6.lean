-- Prove2me | solution 1 for QAmpEst.Est.eq_6
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:14.323776+00:00
-- url     : https://prove2.me/submissions/c0b56226-9c15-4ce7-aa80-db115c789be4

import Mathlib
import Definitions.hex_b8.hex_29.Def_QAmpEst_Est_Setting

open scoped Real Kronecker
open QAmpEst.Est

private theorem combineParts (s c r g b : ℂ) (hs : s ≠ 0) (hc : c ≠ 0) (hr : r ^ 2 = 2) :
    (-Complex.I / r) *
      ((c + s * Complex.I) * (1 / r * (1 / s * g + Complex.I * (1 / c) * b)) -
       (c + -s * Complex.I) * (1 / r * (1 / s * g - Complex.I * (1 / c) * b))) =
      g + b := by
  calc
    _ = -(Complex.I ^ 2) * (2 / r ^ 2) *
        (s * (1 / s) * g + c * (1 / c) * b) := by ring
    _ = g + b := by simp [Complex.I_sq, hr, hs, hc]

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A ∈ Matrix.unitaryGroup ι ℂ) (χ : ι → Bool) (z0 : ι)
    (ha0 : 0 < succProb A χ z0) (ha1 : succProb A χ z0 < 1) :
    let θ := theta (succProb A χ z0)
    initState A z0 =
      (-Complex.I / (Real.sqrt 2 : ℂ)) •
        (Complex.exp ((θ : ℂ) * Complex.I) • psiPlus A χ z0 -
          Complex.exp (-(θ : ℂ) * Complex.I) • psiMinus A χ z0) := by
  intro θ
  have hsin : Real.sin θ = Real.sqrt (succProb A χ z0) :=
    Real.sin_arcsin (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (Real.sqrt_nonneg _))
      (Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using ha1.le⟩)
  have hcos : Real.cos θ = Real.sqrt (1 - succProb A χ z0) := by
    rw [show θ = Real.arcsin (Real.sqrt (succProb A χ z0)) from rfl,
      Real.cos_arcsin, Real.sq_sqrt ha0.le]
  have hs : (Real.sqrt (succProb A χ z0) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 ha0).ne'
  have hc : (Real.sqrt (1 - succProb A χ z0) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (sub_pos.mpr ha1)).ne'
  have hr : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  funext x
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, psiPlus, psiMinus,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, hcos, hsin]
  rw [combineParts _ _ _ _ _ hs hc hr]
  cases hx : χ x <;> simp [goodPart, badPart, hx]
