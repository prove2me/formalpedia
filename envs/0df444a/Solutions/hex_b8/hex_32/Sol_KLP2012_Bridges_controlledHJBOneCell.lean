-- Prove2me | solution 1 for KLP2012.Bridges.controlledHJBOneCell
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:29:31.387169+00:00
-- url     : https://prove2.me/submissions/cce24e2f-fc09-45ab-999f-7824f64b63f9

import Mathlib
open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (M L : ℝ) (hM : ∀ z, ‖deriv f z‖≤M)
    (hL : ∀ y z : ℝ, ‖deriv f y-deriv f z‖≤L*‖y-z‖) (hL0 : 0≤L)
    (x j d : Ω → ℝ) (A : Set Ω) (hAm : MeasurableSet A)
    (h q δ e₀ e₁ : ℝ) (hh : 0<h) (hδ : 0≤δ)
    (hd : ∀ ω,0≤d ω ∧ d ω≤δ*h)
    (hp₀ : 0≤e₀) (hp₁ : 0≤e₁) (hp : e₁≤e₀)
    (G : ℝ → ℝ)
    (hHJB : ∀ ω ∈ A,∀ r∈Icc (0:ℝ) δ, G (x ω)+r*(1-deriv f (x ω))≤0)
    (hR : ∀ ω, ‖f (x ω+j ω-d ω)-f (x ω+j ω)+d ω*deriv f (x ω)‖≤
      d ω*min (2*M) (L*(‖j ω‖+d ω)))
    (hH : IntegrableOn (fun ω=> e₀*h*G (x ω)) A P)
    (hS : IntegrableOn (fun ω=> e₁*f (x ω+j ω)-e₀*f (x ω)) A P)
    (hV : IntegrableOn (fun ω=> e₁*f (x ω+j ω-d ω)-e₀*f (x ω)+e₁*d ω) A P)
    (hE : IntegrableOn (fun ω=>e₁*(δ*h)*min (2*M) (L*(‖j ω‖+δ*h))) A P)
    (hSbound : (∫ ω in A,e₁*f (x ω+j ω)-e₀*f (x ω) ∂P) ≤
      (∫ ω in A,e₀*h*G (x ω) ∂P)+q) :
    (∫ ω in A, e₁*f (x ω+j ω-d ω)-e₀*f (x ω)+e₁*d ω ∂P) ≤
      q+∫ ω in A,e₁*(δ*h)*min (2*M) (L*(‖j ω‖+δ*h)) ∂P := by
  have hM0 : 0≤M := (norm_nonneg _).trans (hM 0)
  let S (ω : Ω) := e₁*f (x ω+j ω)-e₀*f (x ω)
  let R (ω : Ω) := e₁*(δ*h)*min (2*M) (L*(‖j ω‖+δ*h))
  let B (ω : Ω) := e₀*h*G (x ω)
  let Z (ω : Ω) := e₁*f (x ω+j ω-d ω)-e₀*f (x ω)+e₁*d ω
  have hpoint (ω : Ω) (hω : ω∈A) : Z ω≤S ω+R ω-B ω := by
    have h1 : e₀*h*G (x ω)+e₁*d ω*(1-deriv f (x ω)) ≤ 0 := by
      rcases eq_or_lt_of_le hp₀ with h0|h0
      · have hz : e₁=0 := le_antisymm (h0 ▸ hp) hp₁
        simp [←h0,hz]
      · have den : 0<e₀*h := mul_pos h0 hh
        have hr : (e₁*d ω)/(e₀*h) ∈ Icc (0:ℝ) δ := by
          refine ⟨div_nonneg (mul_nonneg hp₁ (hd ω).1) den.le,?_⟩
          apply (div_le_iff₀ den).2
          calc e₁*d ω ≤ e₀*(δ*h) := mul_le_mul hp (hd ω).2 (hd ω).1 hp₀
            _ = δ*(e₀*h) := by ring
        have hDrift := mul_nonpos_of_nonneg_of_nonpos den.le (hHJB ω hω _ hr)
        have he : e₀*h*(G (x ω)+e₁*d ω/(e₀*h)*(1-deriv f (x ω))) =
            e₀*h*G (x ω)+e₁*d ω*(1-deriv f (x ω)) := by field_simp [h0.ne',hh.ne'] <;> ring
        rwa [he] at hDrift
    have hm : 0 ≤ min (2*M) (L*(‖j ω‖+δ*h)) :=
      le_min (by positivity) (mul_nonneg hL0 (add_nonneg (norm_nonneg _) (mul_nonneg hδ hh.le)))
    have hLe : L*(‖j ω‖+d ω)≤L*(‖j ω‖+δ*h) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (hd ω).2) hL0
    have h2 := mul_le_mul (hd ω).2
      (min_le_min (show 2*M≤2*M from le_rfl) hLe)
      (le_min (mul_nonneg (by norm_num : 0≤(2:ℝ)) hM0)
        (mul_nonneg hL0 (add_nonneg (norm_nonneg (j ω)) (hd ω).1))) (mul_nonneg hδ hh.le)
    have hAbs : |f (x ω+j ω-d ω)-f (x ω+j ω)+d ω*deriv f (x ω)| ≤
      d ω*min (2*M) (L*(‖j ω‖+d ω)) := by simpa only [Real.norm_eq_abs] using hR ω
    have hEll : f (x ω+j ω-d ω)-f (x ω+j ω)+d ω*deriv f (x ω) ≤
        (δ*h)*min (2*M) (L*(‖j ω‖+δ*h)) :=
      (le_abs_self _).trans (hAbs.trans h2)
    have h3 := mul_le_mul_of_nonneg_left hEll hp₁
    dsimp only [Z,S,R,B]
    nlinarith only [h1,h3]
  have hZ : (∫ ω in A,Z ω ∂P) ≤ ∫ ω in A,S ω+R ω-B ω ∂P := by
    exact integral_mono_ae hV ((hS.add hE).sub hH)
      ((ae_restrict_iff' hAm).2 (Eventually.of_forall hpoint))

  have hS' : IntegrableOn S A P := hS
  have hR' : IntegrableOn R A P := hE
  have hB' : IntegrableOn B A P := hH
  have hSR : IntegrableOn (fun ω=>S ω+R ω) A P := hS'.add hR'
  rw [integral_sub hSR hB',integral_add hS' hR'] at hZ
  change (∫ ω in A,Z ω ∂P)≤q+∫ ω in A,R ω ∂P
  linarith only [hSbound,hZ]
