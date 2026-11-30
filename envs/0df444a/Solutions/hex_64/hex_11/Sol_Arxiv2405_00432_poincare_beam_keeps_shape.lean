-- Prove2me | solution 1 for Arxiv2405_00432.poincare_beam_keeps_shape
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-27T15:07:32.555801+00:00
-- url     : https://prove2.me/submissions/91cb1277-dc73-4e2f-8e23-e0549726123e

import Mathlib
import Definitions.hex_ae.hex_09.Def_Arxiv2405_00432_Basic

open Matrix
open Arxiv2405_00432
theorem solution (w0 lam : ℝ) (hw0 : 0 < w0) (hlam : 0 < lam) :
    modeOrder 1 0 = 2 ∧ modeOrder 0 2 = 2 ∧
    (∀ z : ℝ, gouyPhase 1 0 w0 lam z = gouyPhase 0 2 w0 lam z) ∧
    (∀ r φ z : ℝ, 0 ≤ r →
      stokes (poincareBeam w0 lam r φ z) =
        (w0 / beamWidth w0 lam z) ^ 2 •
          stokes (poincareBeam w0 lam (r * w0 / beamWidth w0 lam z) φ 0)) := by
  have hm1 : modeOrder 1 0 = 2 := by decide
  have hm2 : modeOrder 0 2 = 2 := by decide
  have hg : ∀ z : ℝ, gouyPhase 1 0 w0 lam z = gouyPhase 0 2 w0 lam z := by
    intro z; simp only [gouyPhase, hm1, hm2]
  refine ⟨hm1, hm2, hg, ?_⟩
  intro r φ z _
  set w := beamWidth w0 lam z with hwdef
  have hwpos : 0 < w := mul_pos hw0 (Real.sqrt_pos.2 (by positivity))
  have hw0' : beamWidth w0 lam 0 = w0 := by simp [beamWidth]
  set c := w0 / w with hc
  set E : ℂ := Complex.exp (-(Complex.I * ((2 * Real.pi / lam * r ^ 2 * z /
      (2 * (z ^ 2 + rayleighRange w0 lam ^ 2)) : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((gouyPhase 1 0 w0 lam z : ℝ) : ℂ)) with hE
  have hEn : Complex.normSq E = 1 := by
    rw [hE, Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    have h1 : ∀ q : ℝ, ‖Complex.exp (-(Complex.I * (q : ℂ)))‖ = 1 := by
      intro q; rw [Complex.norm_exp]; simp
    have h2 : ‖Complex.exp (Complex.I * ((gouyPhase 1 0 w0 lam z : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [h1, h2]; norm_num
  have hscale : ∀ (p : ℕ) (ℓ : ℤ), modeOrder p ℓ = 2 →
      lgMode p ℓ w0 lam r φ z = ((c : ℝ) : ℂ) * E * lgMode p ℓ w0 lam (r * w0 / w) φ 0 := by
    intro p ℓ hpl
    have hG : gouyPhase p ℓ w0 lam z = gouyPhase 1 0 w0 lam z := by
      simp only [gouyPhase, hpl, hm1]
    have hG0 : gouyPhase p ℓ w0 lam 0 = 0 := by simp [gouyPhase]
    have e1 : Real.sqrt 2 * (r * w0 / w) / w0 = Real.sqrt 2 * r / w := by
      field_simp
    have e2 : 2 * (r * w0 / w) ^ 2 / w0 ^ 2 = 2 * r ^ 2 / w ^ 2 := by
      field_simp
    have e3 : (r * w0 / w) ^ 2 / w0 ^ 2 = r ^ 2 / w ^ 2 := by
      field_simp
    unfold lgMode
    rw [hw0', hG0, hG, e1, e2, e3, ← hwdef]
    simp only [mul_zero, zero_div, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one]
    rw [hE, hc]
    have : Real.sqrt (2 * (p.factorial : ℝ) / (Real.pi * ((p + ℓ.natAbs).factorial : ℝ))) / w =
        w0 / w * (Real.sqrt (2 * (p.factorial : ℝ) / (Real.pi * ((p + ℓ.natAbs).factorial : ℝ))) / w0) := by
      field_simp
    rw [this]
    push_cast
    ring
  have h1 := hscale 1 0 hm1
  have h2 := hscale 0 2 hm2
  set a := lgMode 1 0 w0 lam (r * w0 / w) φ 0
  set b := lgMode 0 2 w0 lam (r * w0 / w) φ 0
  have hEE : (starRingEnd ℂ) E * E = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, hEn]; simp
  have hEE' : E * (starRingEnd ℂ) E = 1 := by rw [mul_comm]; exact hEE
  have k2 : (starRingEnd ℂ) ((c : ℂ) * E * a) * ((c : ℂ) * E * b) =
      ((c ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) a * b) := by
    simp only [map_mul, Complex.conj_ofReal]; push_cast
    linear_combination ((c : ℂ) ^ 2 * (starRingEnd ℂ) a * b) * hEE
  have k3 : ((c : ℂ) * E * a) * (starRingEnd ℂ) ((c : ℂ) * E * b) =
      ((c ^ 2 : ℝ) : ℂ) * (a * (starRingEnd ℂ) b) := by
    simp only [map_mul, Complex.conj_ofReal]; push_cast
    linear_combination ((c : ℂ) ^ 2 * a * (starRingEnd ℂ) b) * hEE'
  have hp : poincareBeam w0 lam r φ z = ![(c : ℂ) * E * a, (c : ℂ) * E * b] := by
    simp only [poincareBeam, h1, h2]
  have hp0 : poincareBeam w0 lam (r * w0 / w) φ 0 = ![a, b] := rfl
  rw [hp, hp0]
  funext j
  fin_cases j
  · simp [stokes, Complex.normSq_mul, hEn]; ring
  · simp [stokes, Complex.normSq_mul, hEn]; ring
  · show 2 * ((starRingEnd ℂ) ((c : ℂ) * E * a) * ((c : ℂ) * E * b)).re =
        c ^ 2 * (2 * ((starRingEnd ℂ) a * b).re)
    rw [k2, Complex.re_ofReal_mul]; ring
  · show 2 * (((c : ℂ) * E * a) * (starRingEnd ℂ) ((c : ℂ) * E * b)).im =
        c ^ 2 * (2 * (a * (starRingEnd ℂ) b).im)
    rw [k3, Complex.im_ofReal_mul]; ring


