-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_id_int
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T22:19:27.382857+00:00
-- url     : https://prove2.me/submissions/7437067a-0184-4457-b4bd-81514b2d210f

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

theorem solution :
    ∀ (a : ℕ → ℝ) (γ : Measure ℝ),
      γ (Set.Icc 0 1)ᶜ = 0 →
      (∀ k : ℕ, a k = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ) →
      ∀ n : ℕ, 1 ≤ n →
        ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((n : ℝ) + 1 - 1) ∂γ = a n := by
  intro a γ _hγsupp hmom n hn
  have hn0 : n ≠ 0 := by omega
  -- The Icc and Ioc integrals of u^n agree: they differ only by the {0}
  -- slice, where u^n vanishes. Proved in lintegral form, which carries no
  -- integrability side conditions (junk-safe).
  have hI : ∫ u in Set.Icc (0 : ℝ) 1, u ^ n ∂γ = ∫ u in Set.Ioc (0 : ℝ) 1, u ^ n ∂γ := by
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) {0} := by
      rw [Set.disjoint_singleton_right]
      simp
    have hunion : Set.Ioc (0 : ℝ) 1 ∪ {0} = Set.Icc 0 1 := by
      ext u
      simp only [Set.mem_union, Set.mem_Ioc, Set.mem_singleton_iff, Set.mem_Icc]
      constructor
      · rintro (⟨h0, h1⟩ | rfl)
        · exact ⟨le_of_lt h0, h1⟩
        · exact ⟨le_refl 0, zero_le_one⟩
      · rintro ⟨h0, h1⟩
        rcases eq_or_lt_of_le h0 with rfl | h
        · exact Or.inr rfl
        · exact Or.inl ⟨h, h1⟩
    have hsm : ∀ s : Set ℝ, MeasurableSet s →
        AEStronglyMeasurable (fun u : ℝ => u ^ n) (γ.restrict s) :=
      fun s hs => (continuous_pow n).continuousOn.aestronglyMeasurable hs
    have hnnIcc : ∀ᵐ u ∂(γ.restrict (Set.Icc 0 1)), (0 : ℝ) ≤ u ^ n := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
      exact pow_nonneg (Set.mem_Icc.1 hu).1 n
    have hnnIoc : ∀ᵐ u ∂(γ.restrict (Set.Ioc 0 1)), (0 : ℝ) ≤ u ^ n := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
      exact pow_nonneg (le_of_lt (Set.mem_Ioc.1 hu).1) n
    have hL : ∫⁻ u, ENNReal.ofReal (u ^ n) ∂(γ.restrict (Set.Icc 0 1))
        = ∫⁻ u, ENNReal.ofReal (u ^ n) ∂(γ.restrict (Set.Ioc 0 1)) := by
      rw [← hunion, Measure.restrict_union hdisj (measurableSet_singleton 0),
        lintegral_add_measure]
      have h0 : ∫⁻ u, ENNReal.ofReal (u ^ n) ∂(γ.restrict {0}) = 0 := by
        rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac]
        simp [zero_pow hn0]
      rw [h0, add_zero]
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnnIcc (hsm _ measurableSet_Icc),
      MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnnIoc (hsm _ measurableSet_Ioc), hL]
  have hexp : ((n : ℝ) + 1 - 1) = (n : ℝ) := by ring
  simp only [hexp, Real.rpow_natCast]
  rw [← hI]
  exact (hmom n).symm
