-- Prove2me | solution 1 for FiniteEnergyPlane.fderiv_mobius_family_zero
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T18:25:29.576968+00:00
-- url     : https://prove2.me/submissions/fa793bac-176a-4129-94d6-fbb74296c0ae

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul



namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

theorem mobius_mem_closedBall_aux (a : ℂ) (ha : ‖a‖ < 1) (α : ℝ) (z : ℂ)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 - (starRingEnd ℂ) a * z ≠ 0 ∧
      Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z)) ∈
        closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall, dist_zero_right] at hz
  have hne : 1 - (starRingEnd ℂ) a * z ≠ 0 := by
    intro h
    have h1 : (starRingEnd ℂ) a * z = 1 := by linear_combination -h
    have h2 : ‖(starRingEnd ℂ) a * z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      calc ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := by gcongr
        _ < 1 := by linarith
    rw [h1, norm_one] at h2
    exact lt_irrefl _ h2
  refine ⟨hne, ?_⟩
  rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_div, div_le_one (norm_pos_iff.2 hne)]
  have key : Complex.normSq (1 - (starRingEnd ℂ) a * z) - Complex.normSq (z - a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq z) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  have ha2 : Complex.normSq a ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have hz2 : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have hsq : Complex.normSq (z - a) ≤ Complex.normSq (1 - (starRingEnd ℂ) a * z) := by
    nlinarith [mul_nonneg (sub_nonneg.2 ha2) (sub_nonneg.2 hz2)]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

theorem contDiffAt_mobius_family_aux (n : WithTop ℕ∞) (x : (Fin 3 → ℝ) × ℂ)
    (hx1 : ‖x.1‖ ≤ 1 / 2) (hx2 : ‖x.2‖ ≤ 1) :
    ContDiffAt ℝ n (fun x : (Fin 3 → ℝ) × ℂ =>
      Complex.exp ((x.1 2 : ℂ) * Complex.I) *
        ((x.2 - ((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I)) /
          (1 - (starRingEnd ℂ) ((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I) * x.2))) x := by
  have hc : ∀ i : Fin 3, ContDiff ℝ n (fun x : (Fin 3 → ℝ) × ℂ => ((x.1 i : ℝ) : ℂ)) := fun i =>
    Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ i).comp contDiff_fst)
  have hA : ContDiff ℝ n (fun x : (Fin 3 → ℝ) × ℂ => ((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I)) :=
    (hc 0).add ((hc 1).mul contDiff_const)
  have hconj : ContDiff ℝ n (fun x : (Fin 3 → ℝ) × ℂ =>
      (starRingEnd ℂ) ((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I)) :=
    Complex.conjCLE.contDiff.comp hA
  have hden : (1 - (starRingEnd ℂ) ((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I) * x.2) ≠ 0 := by
    have ha : ‖((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I)‖ < 1 := by
      have h0 : |x.1 0| ≤ 1 / 2 := by
        have := norm_le_pi_norm x.1 0; rw [Real.norm_eq_abs] at this; linarith
      have h1 : |x.1 1| ≤ 1 / 2 := by
        have := norm_le_pi_norm x.1 1; rw [Real.norm_eq_abs] at this; linarith
      have hsq : ‖((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I)‖ ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp
        ring
      have h0' := abs_le.1 h0
      have h1' := abs_le.1 h1
      nlinarith [norm_nonneg ((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I)]
    exact (mobius_mem_closedBall_aux _ ha 0 x.2 (by
      rw [mem_closedBall, dist_zero_right]; exact hx2)).1
  have hnum : ContDiff ℝ n (fun x : (Fin 3 → ℝ) × ℂ =>
      x.2 - ((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I)) := contDiff_snd.sub hA
  have hd : ContDiff ℝ n (fun x : (Fin 3 → ℝ) × ℂ =>
      1 - (starRingEnd ℂ) ((x.1 0 : ℂ) + (x.1 1 : ℂ) * Complex.I) * x.2) :=
    contDiff_const.sub (hconj.mul contDiff_snd)
  have hexp : ContDiff ℝ n (fun x : (Fin 3 → ℝ) × ℂ =>
      Complex.exp ((x.1 2 : ℂ) * Complex.I)) := ((hc 2).mul contDiff_const).cexp
  simp_rw [div_eq_mul_inv]
  exact hexp.contDiffAt.mul (hnum.contDiffAt.mul (hd.contDiffAt.inv hden))

theorem fderiv_mobius_family_zero_aux (z : ℂ) (hz : ‖z‖ ≤ 1) (h : Fin 3 → ℝ) :
    fderiv ℝ (fun p : Fin 3 → ℝ =>
      Complex.exp ((p 2 : ℂ) * Complex.I) *
        ((z - ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)) /
          (1 - (starRingEnd ℂ) ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) * z))) 0 h =
      -(h 0 : ℂ) * (1 - z ^ 2) - (h 1 : ℂ) * (Complex.I * (1 + z ^ 2)) +
        (h 2 : ℂ) * (Complex.I * z) := by
  set g : (Fin 3 → ℝ) → ℂ := fun p : Fin 3 → ℝ =>
    Complex.exp ((p 2 : ℂ) * Complex.I) *
      ((z - ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)) /
        (1 - (starRingEnd ℂ) ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) * z)) with hg
  have hdiff : DifferentiableAt ℝ g 0 := by
    have := contDiffAt_mobius_family_aux 1 ((0 : Fin 3 → ℝ), z) (by simp) hz
    have h2 : ContDiffAt ℝ 1 (fun p : Fin 3 → ℝ => ((p, z) : (Fin 3 → ℝ) × ℂ)) 0 :=
      (contDiff_id.prodMk contDiff_const).contDiffAt
    exact (this.comp (0 : Fin 3 → ℝ) h2).differentiableAt one_ne_zero
  have hline : HasDerivAt (fun t : ℝ => t • h) h 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const h
  have hcomp : HasDerivAt (g ∘ fun t : ℝ => t • h) (fderiv ℝ g 0 h) 0 := by
    have := hdiff.hasFDerivAt
    rw [← zero_smul ℝ h] at this
    exact this.comp_hasDerivAt (0 : ℝ) hline |>.congr_deriv (by rw [zero_smul])
  set A : ℂ := (h 0 : ℂ) + (h 1 : ℂ) * Complex.I with hA
  have hfun : (g ∘ fun t : ℝ => t • h) = fun t : ℝ =>
      Complex.exp ((t : ℂ) * ((h 2 : ℂ) * Complex.I)) *
        ((z - (t : ℂ) * A) / (1 - (t : ℂ) * ((starRingEnd ℂ) A) * z)) := by
    funext t
    simp only [Function.comp, hg, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, hA, map_add,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  rw [hfun] at hcomp
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have he : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * ((h 2 : ℂ) * Complex.I)))
      (Complex.exp (((0 : ℝ) : ℂ) * ((h 2 : ℂ) * Complex.I)) * (1 * ((h 2 : ℂ) * Complex.I))) 0 :=
    (ht.mul_const _).cexp
  have hn : HasDerivAt (fun t : ℝ => z - (t : ℂ) * A) (0 - 1 * A) 0 :=
    (hasDerivAt_const _ _).sub (ht.mul_const A)
  have hd : HasDerivAt (fun t : ℝ => 1 - (t : ℂ) * ((starRingEnd ℂ) A) * z)
      (0 - 1 * ((starRingEnd ℂ) A) * z) 0 :=
    (hasDerivAt_const _ _).sub ((ht.mul_const _).mul_const z)
  have hq := hn.div hd (by simp)
  have hall := he.mul hq
  have := hcomp.unique hall
  rw [this]
  simp only [Pi.div_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero, one_mul, mul_one,
    div_one, one_pow, hA, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped ContDiff

theorem solution (z : ℂ) (hz : ‖z‖ ≤ 1) (h : Fin 3 → ℝ) :
    fderiv ℝ (fun p : Fin 3 → ℝ =>
      Complex.exp ((p 2 : ℂ) * Complex.I) *
        ((z - ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)) /
          (1 - (starRingEnd ℂ) ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) * z))) 0 h =
      -(h 0 : ℂ) * (1 - z ^ 2) - (h 1 : ℂ) * (Complex.I * (1 + z ^ 2)) +
        (h 2 : ℂ) * (Complex.I * z) :=
  fderiv_mobius_family_zero_aux z hz h
