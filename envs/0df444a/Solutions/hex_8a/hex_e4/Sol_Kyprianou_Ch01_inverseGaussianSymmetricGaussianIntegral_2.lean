-- Prove2me | solution 2 for Kyprianou.Ch01.inverseGaussianSymmetricGaussianIntegral
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:41:41.561398+00:00
-- url     : https://prove2.me/submissions/f4b72281-1864-47f2-9f09-b19508a17f20

import Theorems.hex_3d.hex_e1.Thm_NullConeGravity_finite_spectrum_gaussian_trace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Set MeasureTheory

private noncomputable def spectralKernel (s t : ℝ) : ℝ :=
  Real.exp (-((s - t) ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t)

private theorem single_mode (s : ℝ) (hs : 0 ≤ s) :
    (∫ t in Ioi (0 : ℝ), spectralKernel s t) = 1 := by
  let C : Matrix (Fin 1) (Fin 1) ℂ := 1
  let D (t : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
    Matrix.diagonal (fun _ => (Real.sqrt (Real.exp (-((s - t) ^ 2) / (4 * t))) : ℂ))
  have h := NullConeGravity.finite_spectrum_gaussian_trace (fun _ => s) (fun _ => hs) C
  change Matrix.trace (C.conjTranspose * C) =
    ∫ t in Ioi (0 : ℝ), Matrix.trace ((C * D t).conjTranspose * (C * D t)) /
      (Real.sqrt (4 * Real.pi * t) : ℂ) at h
  have htrace : Matrix.trace (C.conjTranspose * C) = 1 := by
    simp [C]
  have hd (t : ℝ) : Matrix.trace ((C * D t).conjTranspose * (C * D t)) =
      (Real.exp (-((s - t) ^ 2) / (4 * t)) : ℂ) := by
    rw [show C = 1 from rfl, one_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_one, D, Matrix.diagonal_apply_eq, Complex.star_def,
      Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Real.exp_pos _).le]
  simp_rw [htrace, hd, ← Complex.ofReal_div] at h
  change (1 : ℂ) = ∫ t in Ioi (0 : ℝ), (spectralKernel s t : ℂ) at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h.symm

theorem solution (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    (∫ y in Ioi (0 : ℝ), Real.exp (-a * y ^ 2 - c / y ^ 2)) =
      (Real.sqrt Real.pi / (2 * Real.sqrt a)) * Real.exp (-2 * Real.sqrt (a * c)) := by
  let R := Real.sqrt (a * c)
  let s := 4 * R
  let g : ℝ → ℝ := fun u => (4 * a) • spectralKernel s ((4 * a) * u)
  let f : ℝ → ℝ := fun y => Real.exp (-a * y ^ 2 - c / y ^ 2)
  let K := (2 * Real.sqrt a / Real.sqrt Real.pi) * Real.exp (2 * R)
  have hbase := single_mode s (by dsimp [s, R]; positivity)
  have hg : (∫ u in Ioi (0 : ℝ), g u) = 1 := by
    simp only [g, integral_smul]
    rw [integral_comp_mul_left_Ioi' (spectralKernel s) 0 (show 0 < 4 * a by positivity),
      mul_zero, hbase]
  have hchange := integral_comp_rpow_Ioi_of_pos (g := g) (show (0 : ℝ) < 2 by norm_num)
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at hchange
  simp only [Real.rpow_one, Real.rpow_two, hg] at hchange
  have ha' : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hp' : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hK : 0 < K := by dsimp [K]; positivity
  have hpoint (y : ℝ) (hy : 0 < y) : (2 * y) • g (y ^ 2) = K * f y := by
    have hR : R ^ 2 = a * c := Real.sq_sqrt (by positivity)
    have hden : Real.sqrt (4 * Real.pi * ((4 * a) * y ^ 2)) =
        4 * Real.sqrt Real.pi * Real.sqrt a * y := by
      rw [show 4 * Real.pi * ((4 * a) * y ^ 2) =
          (4 * Real.sqrt Real.pi * Real.sqrt a * y) ^ 2 by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt ha.le]
        ring, Real.sqrt_sq (by positivity)]
    have hexp : -((s - (4 * a) * y ^ 2) ^ 2) / (4 * ((4 * a) * y ^ 2)) =
        2 * R + (-a * y ^ 2 - c / y ^ 2) := by
      dsimp [s]
      calc
        _ = -a * y ^ 2 + 2 * R - R ^ 2 / (a * y ^ 2) := by
          field_simp [ha.ne', hy.ne']
          ring
        _ = _ := by
          rw [hR]
          field_simp [ha.ne', hy.ne']
          ring
    have hratio : (2 * y * (4 * a)) / (4 * Real.sqrt Real.pi * Real.sqrt a * y) =
        2 * Real.sqrt a / Real.sqrt Real.pi := by
      calc
        _ = (2 * y * (4 * (Real.sqrt a * Real.sqrt a))) /
            (4 * Real.sqrt Real.pi * Real.sqrt a * y) := by rw [Real.mul_self_sqrt ha.le]
        _ = _ := by field_simp [ha'.ne', hp'.ne', hy.ne']
    simp only [g, spectralKernel, smul_eq_mul, hden, hexp, Real.exp_add, K, f]
    calc
      _ = (2 * y * (4 * a) / (4 * Real.sqrt Real.pi * Real.sqrt a * y)) *
            (Real.exp (2 * R) * Real.exp (-a * y ^ 2 - c / y ^ 2)) := by ring
      _ = _ := by rw [hratio]; ring
  have hmass : K * (∫ y in Ioi (0 : ℝ), f y) = 1 := by
    rw [← integral_const_mul]
    rw [← hchange]
    exact setIntegral_congr_fun measurableSet_Ioi (fun y hy => (hpoint y hy).symm)
  change (∫ y in Ioi (0 : ℝ), f y) = _
  calc
    _ = 1 / K := (eq_div_iff hK.ne').mpr (by rwa [mul_comm])
    _ = _ := by
      dsimp [K, R]
      rw [show -2 * Real.sqrt (a * c) = -(2 * Real.sqrt (a * c)) by ring, Real.exp_neg]
      field_simp [ha'.ne', hp'.ne', (Real.exp_pos (2 * Real.sqrt (a * c))).ne']
