-- Prove2me | solution 1 for Arxiv1803_10134.quasi_mode_expansion
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T20:13:37.297857+00:00
-- url     : https://prove2.me/submissions/1df29924-a653-4aad-8633-99de8b1c63c9

import Mathlib
import Definitions.hex_eb.hex_de.Def_Arxiv1803_10134_Basic

open Complex MeasureTheory Filter Topology
open Arxiv1803_10134

private lemma prefactorB_ne_zero_complex (rho0 cp cs om : ℝ) (hrho0 : 0 < rho0) (hcp : 0 < cp)
    (hcs : 0 < cs) (hom : 0 < om) : (prefactorB rho0 cp cs om : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  unfold prefactorB
  have hden : 0 < 1 + 2 * (cp / cs) ^ 3 := by positivity
  have hpos : 0 < 12 * Real.pi * rho0 * cp ^ 3 / (om * (1 + 2 * (cp / cs) ^ 3)) := by positivity
  exact hpos.ne'

private lemma biorthogonal_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R L : ι → ι → ℂ) (horth : ∀ m n, L m ⬝ᵥ R n = if m = n then 1 else 0) (u : ι → ℂ) :
    u = ∑ n, (L n ⬝ᵥ u) • R n := by
  let ML : Matrix ι ι ℂ := Matrix.of L
  let MR : Matrix ι ι ℂ := (Matrix.of R).transpose
  have hLR : ML * MR = 1 := by
    ext m n
    simpa [ML, MR, Matrix.mul_apply, dotProduct, Matrix.one_apply] using horth m n
  have hRL : MR * ML = 1 := mul_eq_one_comm.mp hLR
  have h1 : MR.mulVec (ML.mulVec u) = u := by rw [Matrix.mulVec_mulVec, hRL, Matrix.one_mulVec]
  funext i
  have hi := congr_fun h1 i
  rw [← hi]
  simp only [Matrix.mulVec, dotProduct, MR, ML, Matrix.transpose_apply,
    Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun n _ => by ring

theorem solution {N : ℕ} (rho0 cp cs om0 gam0 om : ℝ) (hrho0 : 0 < rho0)
    (hcp : 0 < cp) (hcs : 0 < cs) (hom0 : 0 < om0) (hgam0 : 0 < gam0) (hom : 0 < om)
    (r : Fin N → Space) (hr : Function.Injective r)
    (lam : Idx N → ℂ) (R L : Idx N → Idx N → ℂ)
    (hRL : IsBiorthogonalEigensystem (greenMatrix rho0 cp cs om0 r) lam R L)
    (hden : ∀ n, ((om - qmFreq om0 gam0 (lam n) : ℝ) : ℂ) + I * ((qmWidth gam0 (lam n) / 2 : ℝ) : ℂ) ≠ 0)
    (u v : Idx N → ℂ)
    (hu : u = v + (polarizability (prefactorB rho0 cp cs om) om0 gam0 om /
          (prefactorB rho0 cp cs om : ℂ)) •
        (greenMatrix rho0 cp cs om0 r - I • (1 : Matrix (Idx N) (Idx N) ℂ)).mulVec u) :
    u = ∑ n, ((((-gam0 / 2 : ℝ) : ℂ) * (prefactorB rho0 cp cs om : ℂ) /
          polarizability (prefactorB rho0 cp cs om) om0 gam0 om) *
        ((L n ⬝ᵥ v) / (((om - qmFreq om0 gam0 (lam n) : ℝ) : ℂ) +
          I * ((qmWidth gam0 (lam n) / 2 : ℝ) : ℂ)))) • R n := by
  rcases hRL with ⟨_, hL, horth⟩
  have hBne : (prefactorB rho0 cp cs om : ℂ) ≠ 0 :=
    prefactorB_ne_zero_complex rho0 cp cs om hrho0 hcp hcs hom
  set B : ℂ := (prefactorB rho0 cp cs om : ℂ)
  set α : ℂ := polarizability (prefactorB rho0 cp cs om) om0 gam0 om
  set D0 : ℂ := ((om - om0 : ℝ) : ℂ) + I * ((gam0 / 2 : ℝ) : ℂ)
  have hD0_ne : D0 ≠ 0 := by
    intro h0
    have him : D0.im = 0 := by rw [h0]; simp
    simp [D0] at him
    linarith
  have hgam_ne : ((-gam0 / 2 : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    linarith
  have hα_eq : α = B * ((-gam0 / 2 : ℝ) : ℂ) / D0 := rfl
  have hα_ne : α ≠ 0 := by
    rw [hα_eq]
    exact div_ne_zero (mul_ne_zero hBne hgam_ne) hD0_ne
  have hratio : α / B = ((-gam0 / 2 : ℝ) : ℂ) / D0 := by
    rw [hα_eq]
    field_simp [hBne, hD0_ne]
  have hpref : ((-gam0 / 2 : ℝ) : ℂ) * B / α = D0 := by
    rw [hα_eq, div_div_eq_mul_div, mul_comm B ((-gam0 / 2 : ℝ) : ℂ)]
    exact mul_div_cancel_left₀ D0 (mul_ne_zero hgam_ne hBne)
  have hcoeff : ∀ n, L n ⬝ᵥ u =
      ((((-gam0 / 2 : ℝ) : ℂ) * B / α) *
        ((L n ⬝ᵥ v) / (((om - qmFreq om0 gam0 (lam n) : ℝ) : ℂ) +
          I * ((qmWidth gam0 (lam n) / 2 : ℝ) : ℂ)))) := by
    intro n
    have hdot : L n ⬝ᵥ u = L n ⬝ᵥ v + (α / B) * ((lam n - I) * (L n ⬝ᵥ u)) := by
      have h1 := congr_arg (fun w => L n ⬝ᵥ w) hu
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
      have h2 : L n ⬝ᵥ (greenMatrix rho0 cp cs om0 r - I • (1 : Matrix (Idx N) (Idx N) ℂ)).mulVec u =
          (lam n - I) * (L n ⬝ᵥ u) := by
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec, hL n, smul_dotProduct,
          smul_eq_mul]
        ring
      rw [h2] at h1
      exact h1
    set Dn : ℂ := ((om - qmFreq om0 gam0 (lam n) : ℝ) : ℂ) + I * ((qmWidth gam0 (lam n) / 2 : ℝ) : ℂ)
    have hDn_eq : Dn = D0 - ((-gam0 / 2 : ℝ) : ℂ) * (lam n - I) := by
      apply Complex.ext
      · simp [Dn, D0, qmFreq, qmWidth]; ring
      · simp [Dn, D0, qmFreq, qmWidth]; ring
    have hDn_ne : Dn ≠ 0 := hden n
    have hlin : (Dn / D0) * (L n ⬝ᵥ u) = L n ⬝ᵥ v := by
      rw [hDn_eq, sub_div, div_self hD0_ne]
      rw [hratio] at hdot
      linear_combination hdot
    rw [hpref]
    have hmul : Dn * (L n ⬝ᵥ u) = D0 * (L n ⬝ᵥ v) := by
      have := congr_arg (fun z => D0 * z) hlin
      field_simp [hD0_ne] at this ⊢
      exact this
    field_simp [hDn_ne]
    linear_combination hmul
  rw [biorthogonal_expansion R L horth u]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hcoeff n]
