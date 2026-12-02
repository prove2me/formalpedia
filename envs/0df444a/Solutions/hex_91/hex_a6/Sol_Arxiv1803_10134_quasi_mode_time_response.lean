-- Prove2me | solution 1 for Arxiv1803_10134.quasi_mode_time_response
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T20:39:05.594018+00:00
-- url     : https://prove2.me/submissions/359446be-0fe2-46ab-ab9f-c27b66665b44

import Mathlib
import Definitions.hex_eb.hex_de.Def_Arxiv1803_10134_Basic
import Theorems.hex_83.hex_25.Thm_Arxiv1803_10134_greenMatrix_eigenvalue_im_pos
import Theorems.hex_d8.hex_56.Thm_Arxiv1803_10134_fourier_simple_pole_lower_half_plane

open Complex MeasureTheory Filter Topology
open Arxiv1803_10134

private lemma prefactorB_ne_zero_of_ne (rho0 cp cs om : ℝ) (hrho0 : 0 < rho0) (hcp : 0 < cp)
    (hcs : 0 < cs) (hom : om ≠ 0) : (prefactorB rho0 cp cs om : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  unfold prefactorB
  have hden : 1 + 2 * (cp / cs) ^ 3 ≠ 0 := by positivity
  have hnum : 12 * Real.pi * rho0 * cp ^ 3 ≠ 0 := by
    have := Real.pi_ne_zero
    positivity
  exact div_ne_zero hnum (mul_ne_zero hom hden)

private lemma biorthogonal_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R L : ι → ι → ℂ) (horth : ∀ m n, L m ⬝ᵥ R n = if m = n then 1 else 0) (w : ι → ℂ) :
    w = ∑ n, (L n ⬝ᵥ w) • R n := by
  let ML : Matrix ι ι ℂ := Matrix.of L
  let MR : Matrix ι ι ℂ := (Matrix.of R).transpose
  have hLR : ML * MR = 1 := by
    ext m n
    simpa [ML, MR, Matrix.mul_apply, dotProduct, Matrix.one_apply] using horth m n
  have hRL : MR * ML = 1 := mul_eq_one_comm.mp hLR
  have h1 : MR.mulVec (ML.mulVec w) = w := by rw [Matrix.mulVec_mulVec, hRL, Matrix.one_mulVec]
  funext i
  have hi := congr_fun h1 i
  rw [← hi]
  simp only [Matrix.mulVec, dotProduct, MR, ML, Matrix.transpose_apply,
    Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun n _ => by ring

theorem solution {N : ℕ} (rho0 cp cs om0 gam0 : ℝ) (hrho0 : 0 < rho0)
    (hcp : 0 < cp) (hcs : 0 < cs) (hom0 : 0 < om0) (hgam0 : 0 < gam0)
    (r : Fin N → Space) (hr : Function.Injective r)
    (lam : Idx N → ℂ) (R L : Idx N → Idx N → ℂ)
    (hRL : IsBiorthogonalEigensystem (greenMatrix rho0 cp cs om0 r) lam R L)
    (v : Idx N → ℂ) (u : ℝ → Idx N → ℂ)
    (hu : ∀ om : ℝ, om ≠ 0 → u om = v + (polarizability (prefactorB rho0 cp cs om) om0 gam0 om /
          (prefactorB rho0 cp cs om : ℂ)) •
        (greenMatrix rho0 cp cs om0 r - I • (1 : Matrix (Idx N) (Idx N) ℂ)).mulVec (u om)) :
    (∀ n, 0 < qmWidth gam0 (lam n)) ∧
    ∀ t : ℝ, 0 < t →
      Tendsto (fun T : ℝ => ((2 * Real.pi : ℝ) : ℂ)⁻¹ •
          ∫ om in (-T)..T, cexp (-(I * (om : ℂ) * (t : ℂ))) • (u om - v)) atTop
        (𝓝 (∑ n, (((gam0 / 2 : ℝ) : ℂ) * (1 + I * lam n) * (L n ⬝ᵥ v) *
          cexp (-(I * (qmFreq om0 gam0 (lam n) : ℂ) * (t : ℂ)) -
            ((qmWidth gam0 (lam n) / 2 : ℝ) : ℂ) * (t : ℂ))) • R n)) := by
  rcases hRL with ⟨hR, hL, horth⟩
  have hwidth : ∀ n, 0 < qmWidth gam0 (lam n) := by
    intro n
    have hRn_ne : R n ≠ 0 := by
      intro h0
      have h1 := horth n n
      rw [h0, dotProduct_zero, if_pos rfl] at h1
      exact zero_ne_one h1
    have him : 0 < (lam n).im :=
      greenMatrix_eigenvalue_im_pos rho0 cp cs om0 hrho0 hcp hcs hom0 r hr (lam n) (R n) hRn_ne (hR n)
    unfold qmWidth
    exact mul_pos hgam0 him
  refine ⟨hwidth, ?_⟩
  intro t ht
  have hden_ne : ∀ (om : ℝ) (n : Idx N),
      ((om - qmFreq om0 gam0 (lam n) : ℝ) : ℂ) + I * ((qmWidth gam0 (lam n) / 2 : ℝ) : ℂ) ≠ 0 := by
    intro om n h0
    have him := congr_arg Complex.im h0
    simp at him
    linarith [hwidth n]
  have hdiff_eq : ∀ om : ℝ, om ≠ 0 →
      u om - v = ∑ n, ((((gam0 / 2 : ℝ) : ℂ) * I * (1 + I * lam n) * (L n ⬝ᵥ v)) /
        (((om - qmFreq om0 gam0 (lam n) : ℝ) : ℂ) + I * ((qmWidth gam0 (lam n) / 2 : ℝ) : ℂ))) • R n := by
    intro om hom
    have hBne : (prefactorB rho0 cp cs om : ℂ) ≠ 0 :=
      prefactorB_ne_zero_of_ne rho0 cp cs om hrho0 hcp hcs hom
    set B : ℂ := (prefactorB rho0 cp cs om : ℂ)
    set α : ℂ := polarizability (prefactorB rho0 cp cs om) om0 gam0 om
    set D0 : ℂ := ((om - om0 : ℝ) : ℂ) + I * ((gam0 / 2 : ℝ) : ℂ)
    have hD0_ne : D0 ≠ 0 := by
      intro h0; have := congr_arg Complex.im h0; simp [D0] at this; linarith
    have hratio : α / B = ((-gam0 / 2 : ℝ) : ℂ) / D0 := by
      change (B * ((-gam0 / 2 : ℝ) : ℂ) / D0) / B = _
      field_simp [hBne, hD0_ne]
    rw [biorthogonal_expansion R L horth (u om - v)]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    set Dn : ℂ := ((om - qmFreq om0 gam0 (lam n) : ℝ) : ℂ) + I * ((qmWidth gam0 (lam n) / 2 : ℝ) : ℂ)
    have hDn_ne : Dn ≠ 0 := hden_ne om n
    have hdot : L n ⬝ᵥ u om = L n ⬝ᵥ v + (α / B) * ((lam n - I) * (L n ⬝ᵥ u om)) := by
      have h1 := congr_arg (fun w => L n ⬝ᵥ w) (hu om hom)
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
      have h2 : L n ⬝ᵥ (greenMatrix rho0 cp cs om0 r - I • (1 : Matrix (Idx N) (Idx N) ℂ)).mulVec (u om) =
          (lam n - I) * (L n ⬝ᵥ u om) := by
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec, hL n, smul_dotProduct,
          smul_eq_mul]
        ring
      rw [h2] at h1
      exact h1
    have hDn_eq : Dn = D0 - ((-gam0 / 2 : ℝ) : ℂ) * (lam n - I) := by
      apply Complex.ext
      · simp [Dn, D0, qmFreq, qmWidth]; ring
      · simp [Dn, D0, qmFreq, qmWidth]; ring
    have hlin : Dn * (L n ⬝ᵥ u om) = D0 * (L n ⬝ᵥ v) := by
      have h1 : (Dn / D0) * (L n ⬝ᵥ u om) = L n ⬝ᵥ v := by
        rw [hDn_eq, sub_div, div_self hD0_ne]
        rw [hratio] at hdot
        linear_combination hdot
      have h2 := congr_arg (fun z => D0 * z) h1
      field_simp [hD0_ne] at h2
      exact h2
    have hDdiff : D0 - Dn = ((gam0 / 2 : ℝ) : ℂ) * I * (1 + I * lam n) := by
      rw [hDn_eq]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    have hsub_mul : Dn * (L n ⬝ᵥ (u om - v)) = ((gam0 / 2 : ℝ) : ℂ) * I * (1 + I * lam n) * (L n ⬝ᵥ v) := by
      rw [dotProduct_sub, mul_sub, hlin, ← hDdiff]
      ring
    field_simp [hDn_ne]
    linear_combination hsub_mul
  have hlim_sum : Tendsto (fun T : ℝ =>
      ∑ n : Idx N,
        ((((gam0 / 2 : ℝ) : ℂ) * I * (1 + I * lam n) * (L n ⬝ᵥ v)) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ om in (-T)..T, cexp (-(I * (om : ℂ) * (t : ℂ))) /
              (((om - qmFreq om0 gam0 (lam n) : ℝ) : ℂ) +
                I * ((qmWidth gam0 (lam n) / 2 : ℝ) : ℂ)))) • R n)
      atTop
      (𝓝 (∑ n : Idx N,
        ((((gam0 / 2 : ℝ) : ℂ) * (1 + I * lam n) * (L n ⬝ᵥ v) *
          cexp (-(I * (qmFreq om0 gam0 (lam n) : ℂ) * (t : ℂ)) -
            ((qmWidth gam0 (lam n) / 2 : ℝ) : ℂ) * (t : ℂ)))) • R n)) := by
    refine tendsto_finset_sum Finset.univ fun n _ => ?_
    have hpole := fourier_simple_pole_lower_half_plane (qmFreq om0 gam0 (lam n))
      (qmWidth gam0 (lam n) / 2) t (by linarith [hwidth n]) ht
    have hscaled := (hpole.const_mul (((gam0 / 2 : ℝ) : ℂ) * I * (1 + I * lam n) * (L n ⬝ᵥ v))).smul_const (R n)
    convert hscaled using 2
    congr 1
    have hI : I * (-I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    calc ((gam0 / 2 : ℝ) : ℂ) * (1 + I * lam n) * (L n ⬝ᵥ v) *
            cexp (-(I * (qmFreq om0 gam0 (lam n) : ℂ) * (t : ℂ)) -
              ((qmWidth gam0 (lam n) / 2 : ℝ) : ℂ) * (t : ℂ))
        = ((gam0 / 2 : ℝ) : ℂ) * (I * (-I)) * (1 + I * lam n) * (L n ⬝ᵥ v) *
            cexp (-(I * (qmFreq om0 gam0 (lam n) : ℂ) * (t : ℂ)) -
              ((qmWidth gam0 (lam n) / 2 : ℝ) : ℂ) * (t : ℂ)) := by rw [hI, mul_one]
      _ = ((gam0 / 2 : ℝ) : ℂ) * I * (1 + I * lam n) * (L n ⬝ᵥ v) *
            (-I * cexp (-(I * (qmFreq om0 gam0 (lam n) : ℂ) * (t : ℂ)) -
              ((qmWidth gam0 (lam n) / 2 : ℝ) : ℂ) * (t : ℂ))) := by ring
  refine hlim_sum.congr fun T => ?_
  have hint_term : ∀ n : Idx N, IntervalIntegrable
      (fun om : ℝ => (cexp (-(I * (om : ℂ) * (t : ℂ))) *
        ((((gam0 / 2 : ℝ) : ℂ) * I * (1 + I * lam n) * (L n ⬝ᵥ v)) /
          (((om - qmFreq om0 gam0 (lam n) : ℝ) : ℂ) +
            I * ((qmWidth gam0 (lam n) / 2 : ℝ) : ℂ)))) • R n) volume (-T) T := by
    intro n
    have hcont : Continuous (fun om : ℝ =>
        (cexp (-(I * (om : ℂ) * (t : ℂ))) *
          ((((gam0 / 2 : ℝ) : ℂ) * I * (1 + I * lam n) * (L n ⬝ᵥ v)) /
            (((om - qmFreq om0 gam0 (lam n) : ℝ) : ℂ) +
              I * ((qmWidth gam0 (lam n) / 2 : ℝ) : ℂ)))) • R n) := by
      refine Continuous.smul (Continuous.mul (by fun_prop)
        (Continuous.div continuous_const (by fun_prop) (fun om => hden_ne om n))) continuous_const
    exact hcont.intervalIntegrable _ _
  have hae : ∀ᵐ om : ℝ ∂volume, om ∈ Set.uIoc (-T) T →
      cexp (-(I * (om : ℂ) * (t : ℂ))) • (u om - v) =
      ∑ n : Idx N, (cexp (-(I * (om : ℂ) * (t : ℂ))) *
        ((((gam0 / 2 : ℝ) : ℂ) * I * (1 + I * lam n) * (L n ⬝ᵥ v)) /
          (((om - qmFreq om0 gam0 (lam n) : ℝ) : ℂ) +
            I * ((qmWidth gam0 (lam n) / 2 : ℝ) : ℂ)))) • R n := by
    filter_upwards [ae_iff.mpr (show volume {om : ℝ | ¬ om ≠ 0} = 0 by
      have : {om : ℝ | ¬ om ≠ 0} = {0} := by ext x; simp
      rw [this]; exact measure_singleton (0 : ℝ))] with om hom _
    rw [hdiff_eq om hom, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_smul]
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_finset_sum (fun n _ => hint_term n), Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hpull : ∫ om in (-T)..T,
      (cexp (-(I * (om : ℂ) * (t : ℂ))) *
        ((((gam0 / 2 : ℝ) : ℂ) * I * (1 + I * lam n) * (L n ⬝ᵥ v)) /
          (((om - qmFreq om0 gam0 (lam n) : ℝ) : ℂ) +
            I * ((qmWidth gam0 (lam n) / 2 : ℝ) : ℂ)))) • R n =
      ((((gam0 / 2 : ℝ) : ℂ) * I * (1 + I * lam n) * (L n ⬝ᵥ v)) *
        ∫ om in (-T)..T, cexp (-(I * (om : ℂ) * (t : ℂ))) /
          (((om - qmFreq om0 gam0 (lam n) : ℝ) : ℂ) +
            I * ((qmWidth gam0 (lam n) / 2 : ℝ) : ℂ))) • R n := by
    rw [intervalIntegral.integral_smul_const, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun om _ => ?_
    ring
  rw [hpull, smul_smul]
  congr 1
  ring
