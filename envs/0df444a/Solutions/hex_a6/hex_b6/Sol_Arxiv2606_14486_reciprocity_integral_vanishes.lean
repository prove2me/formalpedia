-- Prove2me | solution 1 for Arxiv2606_14486.reciprocity_integral_vanishes
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T10:14:27.206027+00:00
-- url     : https://prove2.me/submissions/e4241dd3-d639-4b99-aba5-34a15be28b57

import Mathlib
import Definitions.hex_7d.hex_a8.Def_Arxiv2606_14486_Basic

open MeasureTheory Arxiv2606_14486

lemma pd_mul {x : Fin 3 → ℝ} (f g : (Fin 3 → ℝ) → ℂ) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : Fin 3 → ℝ) :
    fderiv ℝ (fun y => f y * g y) x v = f x * fderiv ℝ g x v + g x * fderiv ℝ f x v := by
  rw [fderiv_fun_mul hf hg]; simp

lemma pd_sub {x : Fin 3 → ℝ} (f g : (Fin 3 → ℝ) → ℂ) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : Fin 3 → ℝ) :
    fderiv ℝ (fun y => f y - g y) x v = fderiv ℝ f x v - fderiv ℝ g x v := by
  rw [fderiv_fun_sub hf hg]; rfl

lemma ris_div_zero (ω : ℝ) (eps mu : Matrix (Fin 3) (Fin 3) ℂ)
    (heps : eps.transpose = eps) (hmu : mu.transpose = mu)
    (E₁ H₁ E₂ H₂ : (Fin 3 → ℝ) → Fin 3 → ℂ) (x : Fin 3 → ℝ)
    (dE₁ : DifferentiableAt ℝ E₁ x) (dH₁ : DifferentiableAt ℝ H₁ x)
    (dE₂ : DifferentiableAt ℝ E₂ x) (dH₂ : DifferentiableAt ℝ H₂ x)
    (cE₁ : curl E₁ x = (-(Complex.I * ω)) • mu.mulVec (H₁ x))
    (cH₁ : curl H₁ x = (Complex.I * ω) • eps.mulVec (E₁ x))
    (cE₂ : curl E₂ x = (-(Complex.I * ω)) • mu.mulVec (H₂ x))
    (cH₂ : curl H₂ x = (Complex.I * ω) • eps.mulVec (E₂ x)) :
    ∑ i : Fin 3, fderiv ℝ (fun y => (crossProduct (E₁ y) (H₂ y) - crossProduct (E₂ y) (H₁ y)) i) x
      (Pi.single i 1) = 0 := by
  have dc : ∀ (G : (Fin 3 → ℝ) → Fin 3 → ℂ), DifferentiableAt ℝ G x →
      ∀ k, DifferentiableAt ℝ (fun y => G y k) x := fun G hG k => differentiableAt_pi.1 hG k
  have hd := fun k => dc E₁ dE₁ k
  have hd2 := fun k => dc H₁ dH₁ k
  have hd3 := fun k => dc E₂ dE₂ k
  have hd4 := fun k => dc H₂ dH₂ k
  have s01 : mu 1 0 = mu 0 1 := by simpa using congrFun (congrFun hmu 0) 1
  have s02 : mu 2 0 = mu 0 2 := by simpa using congrFun (congrFun hmu 0) 2
  have s12 : mu 2 1 = mu 1 2 := by simpa using congrFun (congrFun hmu 1) 2
  have t01 : eps 1 0 = eps 0 1 := by simpa using congrFun (congrFun heps 0) 1
  have t02 : eps 2 0 = eps 0 2 := by simpa using congrFun (congrFun heps 0) 2
  have t12 : eps 2 1 = eps 1 2 := by simpa using congrFun (congrFun heps 1) 2
  have comp : ∀ (v w : Fin 3 → ℂ) (k : Fin 3), (v = w) → v k = w k := fun v w k h => h ▸ rfl
  have e10 := comp _ _ 0 cE₁; have e11 := comp _ _ 1 cE₁; have e12 := comp _ _ 2 cE₁
  have h10 := comp _ _ 0 cH₁; have h11 := comp _ _ 1 cH₁; have h12 := comp _ _ 2 cH₁
  have e20 := comp _ _ 0 cE₂; have e21 := comp _ _ 1 cE₂; have e22 := comp _ _ 2 cE₂
  have h20 := comp _ _ 0 cH₂; have h21 := comp _ _ 1 cH₂; have h22 := comp _ _ 2 cH₂
  simp only [curl, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, s01, s02, s12, t01, t02, t12] at e10 e11 e12 h10 h11 h12 e20 e21 e22 h20 h21 h22
  simp only [pderiv] at e10 e11 e12 h10 h11 h12 e20 e21 e22 h20 h21 h22
  simp only [Fin.sum_univ_three, Pi.sub_apply, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  simp (disch := fun_prop) only [pd_mul, pd_sub]
  linear_combination H₂ x 0 * e10 + H₂ x 1 * e11 + H₂ x 2 * e12
    - (E₁ x 0 * h20 + E₁ x 1 * h21 + E₁ x 2 * h22)
    - (H₁ x 0 * e20 + H₁ x 1 * e21 + H₁ x 2 * e22)
    + (E₂ x 0 * h10 + E₂ x 1 * h11 + E₂ x 2 * h12)

theorem solution (a b : Fin 3 → ℝ) (hab : ∀ i, a i < b i)
    (ω : ℝ) (hω : 0 < ω) (eps mu : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℂ)
    (hmed : IsReciprocalMedium eps mu (boxInterior a b))
    (E₁ H₁ E₂ H₂ : (Fin 3 → ℝ) → Fin 3 → ℂ)
    (hE₁ : ContinuousOn E₁ (Set.Icc a b)) (hH₁ : ContinuousOn H₁ (Set.Icc a b))
    (hE₂ : ContinuousOn E₂ (Set.Icc a b)) (hH₂ : ContinuousOn H₂ (Set.Icc a b))
    (h₁ : IsSourceFreeMaxwellOn ω eps mu (boxInterior a b) E₁ H₁)
    (h₂ : IsSourceFreeMaxwellOn ω eps mu (boxInterior a b) E₂ H₂) :
    reciprocityIntegral a b E₁ H₁ E₂ H₂ = 0 := by
  set F : (Fin 3 → ℝ) → Fin 3 → ℂ := fun x =>
    crossProduct (E₁ x) (H₂ x) - crossProduct (E₂ x) (H₁ x) with hF
  have hdiv : ∀ x ∈ boxInterior a b,
      ∑ i : Fin 3, fderiv ℝ (fun y => F y i) x (Pi.single i 1) = 0 := by
    intro x hx
    obtain ⟨d1, d2, c1, c2⟩ := h₁ x hx
    obtain ⟨d3, d4, c3, c4⟩ := h₂ x hx
    exact ris_div_zero ω (eps x) (mu x) (hmed x hx).1 (hmed x hx).2 E₁ H₁ E₂ H₂ x
      d1 d2 d3 d4 c1 c2 c3 c4
  have hFc : ContinuousOn F (Set.Icc a b) := by
    have hc : ∀ (u v : (Fin 3 → ℝ) → Fin 3 → ℂ), ContinuousOn u (Set.Icc a b) →
        ContinuousOn v (Set.Icc a b) →
        ContinuousOn (fun x => crossProduct (u x) (v x)) (Set.Icc a b) := by
      intro u v hu hv
      have hu' := fun k => continuousOn_pi.1 hu k
      have hv' := fun k => continuousOn_pi.1 hv k
      refine continuousOn_pi.2 fun k => ?_
      simp only [cross_apply]
      fin_cases k
      · exact ((hu' 1).mul (hv' 2)).sub ((hu' 2).mul (hv' 1))
      · exact ((hu' 2).mul (hv' 0)).sub ((hu' 0).mul (hv' 2))
      · exact ((hu' 0).mul (hv' 1)).sub ((hu' 1).mul (hv' 0))
    exact (hc _ _ hE₁ hH₂).sub (hc _ _ hE₂ hH₁)
  have hFd : ∀ x ∈ boxInterior a b, DifferentiableAt ℝ F x := by
    intro x hx
    have hd : ∀ (u v : (Fin 3 → ℝ) → Fin 3 → ℂ), DifferentiableAt ℝ u x →
        DifferentiableAt ℝ v x → DifferentiableAt ℝ (fun x => crossProduct (u x) (v x)) x := by
      intro u v hu hv
      have hu' := fun k => differentiableAt_pi.1 hu k
      have hv' := fun k => differentiableAt_pi.1 hv k
      refine differentiableAt_pi.2 fun k => ?_
      simp only [cross_apply]
      fin_cases k
      · exact ((hu' 1).mul (hv' 2)).sub ((hu' 2).mul (hv' 1))
      · exact ((hu' 2).mul (hv' 0)).sub ((hu' 0).mul (hv' 2))
      · exact ((hu' 0).mul (hv' 1)).sub ((hu' 1).mul (hv' 0))
    exact (hd _ _ (h₁ x hx).1 (h₂ x hx).2.1).sub (hd _ _ (h₂ x hx).1 (h₁ x hx).2.1)
  have hae : (boxInterior a b : Set (Fin 3 → ℝ)) =ᵐ[volume] Set.Icc a b :=
    Measure.univ_pi_Ioo_ae_eq_Icc
  have hmeas : MeasurableSet (boxInterior a b) :=
    MeasurableSet.univ_pi fun i => measurableSet_Ioo
  have key := integral_divergence_of_hasFDerivAt_off_countable' (n := 2) (E := ℂ)
    a b (fun i => (hab i).le) (fun i x => F x i) (fun i x => fderiv ℝ (fun y => F y i) x) ∅
    Set.countable_empty (fun i => continuousOn_pi.1 hFc i)
    (fun x hx i => ((differentiableAt_pi.1 (hFd x hx.1) i)).hasFDerivAt) ?_
  · unfold reciprocityIntegral boxFlux
    rw [← key, ← setIntegral_congr_set hae, setIntegral_congr_fun hmeas hdiv]
    simp
  · rw [← integrableOn_congr_set_ae hae]
    exact (integrableOn_zero).congr_fun (fun x hx => (hdiv x hx).symm) hmeas
