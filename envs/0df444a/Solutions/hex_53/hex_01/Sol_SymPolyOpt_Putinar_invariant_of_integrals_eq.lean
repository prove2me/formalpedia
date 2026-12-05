-- Prove2me | solution 1 for SymPolyOpt.Putinar.invariant_of_integrals_eq
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T16:10:51.897412+00:00
-- url     : https://prove2.me/submissions/b8713a93-6e7c-4b87-b3ad-9fdd8a3c0021

import Mathlib
import Definitions.hex_ed.hex_0d.Def_SymPolyOpt_Putinar_Setting

open MeasureTheory MvPolynomial SymPolyOpt.Putinar

lemma sympoly_eval_polyAct {n : ℕ} (τ : GL (Fin n) ℝ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : eval x (polyAct τ p) = eval (ptAct τ⁻¹ x) p := by
  unfold polyAct ptAct
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]
    congr 1
    simp only [map_sum, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [MvPolynomial.smul_eval, eval_X]

lemma sympoly_ptAct_continuous {n : ℕ} (σ : GL (Fin n) ℝ) : Continuous (ptAct σ) := by
  unfold ptAct
  exact Continuous.matrix_mulVec continuous_const continuous_id

/-- polynomial functions as a subalgebra of `C(ℝⁿ, ℝ)` -/
noncomputable def sympolyHom (n : ℕ) : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(Fin n → ℝ, ℝ) :=
  aeval (fun i => ⟨fun x => x i, continuous_apply i⟩)

lemma sympolyHom_apply {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    sympolyHom n p x = eval x p := by
  unfold sympolyHom
  induction p using MvPolynomial.induction_on with
  | C a => simp [_root_.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma sympoly_sep (n : ℕ) : (sympolyHom n).range.SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h; push Not at h; exact hxy (funext h)
  refine ⟨fun z => z i, ⟨sympolyHom n (X i), ⟨X i, rfl⟩, ?_⟩, hi⟩
  funext z; simp [sympolyHom_apply]

theorem solution {n m : ℕ} (G : Subgroup (GL (Fin n) ℝ)) [Fintype G]
    (g : Fin m → MvPolynomial (Fin n) ℝ) (hK : IsCompact (feasK g))
    (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] (hμK : μ (feasK g)ᶜ = 0)
    (hint : ∀ σ ∈ G, ∀ h : MvPolynomial (Fin n) ℝ,
      ∫ x, eval x h ∂μ = ∫ x, eval x (polyAct σ h) ∂μ) :
    IsGInvariantMeasure G μ := by
  intro σ hσ
  have hc := sympoly_ptAct_continuous σ
  have hae : ∀ᵐ x ∂μ, x ∈ feasK g := measure_eq_zero_iff_ae_notMem.mp hμK |>.mono
    (fun x hx => by simpa using hx)
  have hrestrict : μ.restrict (feasK g) = μ := Measure.restrict_eq_self_of_ae_mem hae
  have integ : ∀ F : (Fin n → ℝ) → ℝ, Continuous F → Integrable F μ := by
    intro F hF
    have := hF.continuousOn.integrableOn_compact (μ := μ) hK
    rwa [IntegrableOn, hrestrict] at this
  have : IsFiniteMeasure (μ.map (ptAct σ)) := inferInstance
  symm
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hc.aemeasurable f.continuous.aestronglyMeasurable]
  -- polynomial identity
  have hpoly : ∀ p : MvPolynomial (Fin n) ℝ,
      ∫ x, eval x p ∂μ = ∫ x, eval (ptAct σ x) p ∂μ := by
    intro p
    rw [hint σ⁻¹ (inv_mem hσ) p]
    congr 1; funext x; rw [sympoly_eval_polyAct, inv_inv]
  set C : Set (Fin n → ℝ) := feasK g ∪ ptAct σ '' feasK g
  have hC : IsCompact C := hK.union (hK.image hc)
  set c := μ.real Set.univ
  apply eq_of_forall_dist_le
  intro ε hε
  have hε' : 0 < ε / (2 * (c + 1)) := by positivity
  obtain ⟨q, ⟨p, rfl⟩, hq⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (sympoly_sep n) (f : C(Fin n → ℝ, ℝ)) hC hε'
  replace hq : ∀ x ∈ C, ‖eval x p - f x‖ < ε / (2 * (c + 1)) := fun x hx => by
    simpa [sympolyHom_apply] using hq x hx
  have hpc : Continuous fun x : Fin n → ℝ => eval x p := MvPolynomial.continuous_eval p
  have h1 : ‖∫ x, f x ∂μ - ∫ x, eval x p ∂μ‖ ≤ ε / (2 * (c + 1)) * c := by
    rw [← integral_sub (f.integrable μ) (integ _ hpc)]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [hae] with x hx
    rw [norm_sub_rev]; exact (hq x (Or.inl hx)).le
  have h2 : ‖∫ x, f (ptAct σ x) ∂μ - ∫ x, eval (ptAct σ x) p ∂μ‖ ≤ ε / (2 * (c + 1)) * c := by
    rw [← integral_sub (integ (fun x => f (ptAct σ x)) (f.continuous.comp hc))
      (integ (fun x => eval (ptAct σ x) p) (hpc.comp hc))]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [hae] with x hx
    rw [norm_sub_rev]; exact (hq _ (Or.inr ⟨x, hx, rfl⟩)).le
  have hc0 : 0 ≤ c := measureReal_nonneg
  have key : ε / (2 * (c + 1)) * c ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [hpoly p] at h1
  rw [dist_eq_norm]
  calc ‖∫ x, f x ∂μ - ∫ x, f (ptAct σ x) ∂μ‖
      = ‖(∫ x, f x ∂μ - ∫ x, eval (ptAct σ x) p ∂μ) -
          (∫ x, f (ptAct σ x) ∂μ - ∫ x, eval (ptAct σ x) p ∂μ)‖ := by ring_nf
    _ ≤ _ := norm_sub_le _ _
    _ ≤ ε := by linarith
