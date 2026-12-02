-- Prove2me | solution 1 for TIESharp.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:38:14.071521+00:00
-- url     : https://prove2.me/submissions/27d70234-8895-48bc-ab46-a4cf68264ced

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

set_option autoImplicit false

open MeasureTheory
namespace TIESharp

/-- **Lemma 5.4 (Covariance bound for a maximum)** (Li, *Sharp Bounds for Truthful-in-Expectation
Scheduling*, arXiv:2611.05134, Lemma 5.4, p.25). Let `L_1, …, L_n` be jointly distributed bounded
loads and put `µ_i = E[L_i]`. Choose a maximizing machine `I` and write `θ_i = P(I = i)`. Then
`E[max_i L_i] ≤ θ · µ + Σ_i width(L_i) θ_i (1 − θ_i)`.

**Formalization Note.** The loads are measurable functions on a probability space `(Ω, P)`. Each
`L_i` lies almost surely in an interval `[a_i, a_i + w_i]`; the smallest such interval has length
`width(L_i)`, so the statement for every such interval contains the paper's. The maximizer `I` is
any measurable selection with `L_i ≤ L_I` pointwise; a fixed tie-breaking rule is one. -/
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (L : Fin n → Ω → ℝ) (hL : ∀ i, Measurable (L i)) (I : Ω → Fin n)
    (hI : Measurable I) (hmax : ∀ ω i, L i ω ≤ L (I ω) ω) (a w : Fin n → ℝ)
    (hbd : ∀ i, ∀ᵐ ω ∂P, a i ≤ L i ω ∧ L i ω ≤ a i + w i) :
    ∫ ω, (⨆ i, L i ω) ∂P ≤
      ∑ i, (P (I ⁻¹' {i})).toReal * ∫ ω, L i ω ∂P
        + ∑ i, w i * (P (I ⁻¹' {i})).toReal * (1 - (P (I ⁻¹' {i})).toReal)  := by
  classical
  have hLint : ∀ i, Integrable (L i) P := fun i =>
    Integrable.of_bound (hL i).aestronglyMeasurable (max |a i| |a i + w i|)
      ((hbd i).mono fun ω h => by
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · have := le_max_left |a i| |a i + w i|
          have := neg_abs_le (a i)
          linarith [h.1]
        · have := le_max_right |a i| |a i + w i|
          have := le_abs_self (a i + w i)
          linarith [h.2])
  have hAm : ∀ i, MeasurableSet (I ⁻¹' {i}) := fun i => hI (measurableSet_singleton i)
  have hsup : ∀ ω, (⨆ i, L i ω) = ∑ i, (I ⁻¹' {i}).indicator (L i) ω := by
    intro ω
    haveI : Nonempty (Fin n) := ⟨I ω⟩
    have h1 : (⨆ i, L i ω) = L (I ω) ω :=
      le_antisymm (ciSup_le fun i => hmax ω i) (le_ciSup (f := fun j => L j ω) (Set.finite_range _).bddAbove (I ω))
    rw [h1, Finset.sum_eq_single (I ω)]
    · simp
    · intro j _ hj
      have : ω ∉ I ⁻¹' {j} := fun h => hj (Set.mem_singleton_iff.1 h).symm
      simp [Set.indicator_of_notMem this]
    · simp
  have hmain : ∀ i, ∫ ω, (I ⁻¹' {i}).indicator (L i) ω ∂P ≤
      (P (I ⁻¹' {i})).toReal * ∫ ω, L i ω ∂P + w i * (P (I ⁻¹' {i})).toReal * (1 - (P (I ⁻¹' {i})).toReal) := by
    intro i
    set A := I ⁻¹' {i} with hA
    set t := (P A).toReal with ht
    have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
    have ht1 : t ≤ 1 := by
      rw [ht]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    rw [integral_indicator (hAm i)]
    have hAc : MeasurableSet Aᶜ := (hAm i).compl
    have hsplit : ∫ ω, L i ω ∂P = ∫ ω in A, L i ω ∂P + ∫ ω in Aᶜ, L i ω ∂P :=
      (integral_add_compl (hAm i) (hLint i)).symm
    have hP1 : P.real Aᶜ = 1 - t := by
      rw [probReal_compl_eq_one_sub (hAm i)]
      rfl
    have hup : ∫ ω in A, L i ω ∂P ≤ (a i + w i) * t := by
      have := setIntegral_mono_ae (μ := P) (s := A) (hLint i).integrableOn
        (integrableOn_const (C := a i + w i)) ((hbd i).mono fun ω h => h.2)
      rw [setIntegral_const] at this
      simpa [smul_eq_mul, mul_comm, measureReal_def] using this
    have hlow : a i * (1 - t) ≤ ∫ ω in Aᶜ, L i ω ∂P := by
      have := setIntegral_mono_ae (μ := P) (s := Aᶜ) (integrableOn_const (C := a i))
        (hLint i).integrableOn ((hbd i).mono fun ω h => h.1)
      rw [setIntegral_const, hP1] at this
      simpa [smul_eq_mul, mul_comm] using this
    rw [hsplit]
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) ht0, mul_le_mul_of_nonneg_left hup (sub_nonneg.2 ht1), mul_le_mul_of_nonneg_left hlow ht0]
  rw [integral_congr_ae (Filter.Eventually.of_forall hsup), integral_finset_sum _ (fun i _ => (hLint i).indicator (hAm i))]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => hmain i


end TIESharp

