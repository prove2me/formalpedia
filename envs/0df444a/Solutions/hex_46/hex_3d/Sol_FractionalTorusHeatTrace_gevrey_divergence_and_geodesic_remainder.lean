-- Prove2me | solution 1 for FractionalTorusHeatTrace.gevrey_divergence_and_geodesic_remainder
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-03T12:59:12.993351+00:00
-- url     : https://prove2.me/submissions/083d22f3-1526-402c-a069-27f3633a4db7

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence
import Theorems.hex_0b.hex_d0.Thm_FractionalTorusHeatTrace_epsteinExpansionCoeff_gevrey_bounds_and_divergence
import Theorems.hex_c3.hex_8c.Thm_FractionalTorusHeatTrace_gevrey_remainder_and_optimal_truncation

set_option autoImplicit false

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    (∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ m : ℕ,
      |FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ α (m + 1)| ≤
        C * R ^ (m + 1) * ((m + 1).factorial : ℝ) ^ (α - 1)) ∧
    (∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ N : ℕ, ∃ m ≥ N,
      c * r ^ (m + 1) * ((m + 1).factorial : ℝ) ^ (α - 1) ≤
        |FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ α (m + 1)|) ∧
    (∀ t : ℝ, t ≠ 0 →
      ¬ Summable (fun m : ℕ =>
        FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1))) ∧
    (∃ C₁ A : ℝ, 0 < C₁ ∧ 0 < A ∧ ∀ (M : ℕ) (t : ℝ), 0 < t →
      |FractionalTorusHeatTrace.fractionalHeatTrace Λ α t -
        FractionalTorusHeatTrace.weylLeadingTerm d Λ α t -
        ∑ m ∈ Finset.Icc 1 M,
          FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ α m * t ^ m| ≤
        C₁ * A ^ (M + 1) * ((M + 1).factorial : ℝ) ^ (α - 1) *
          (t / FractionalTorusHeatTrace.shortestNonzeroLength Λ ^ α) ^ (M + 1)) ∧
    (∃ C₂ c_geo t₀ : ℝ, 0 < C₂ ∧ 0 < c_geo ∧ 0 < t₀ ∧ ∀ t ∈ Set.Ioo 0 t₀, ∃ M : ℕ,
      |FractionalTorusHeatTrace.fractionalHeatTrace Λ α t -
        FractionalTorusHeatTrace.weylLeadingTerm d Λ α t -
        ∑ m ∈ Finset.Icc 1 M,
          FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ α m * t ^ m| ≤
        C₂ * Real.exp
          (-c_geo * (FractionalTorusHeatTrace.shortestNonzeroLength Λ ^ α / t) ^
            (1 / (α - 1)))) := by
  obtain ⟨hup, hlo, hdiv⟩ :=
    FractionalTorusHeatTrace.epsteinExpansionCoeff_gevrey_bounds_and_divergence d hd Λ α hα1 hα2
  obtain ⟨hrem, hopt⟩ :=
    FractionalTorusHeatTrace.gevrey_remainder_and_optimal_truncation d hd Λ α hα1 hα2
  exact ⟨hup, hlo, hdiv, hrem, hopt⟩
