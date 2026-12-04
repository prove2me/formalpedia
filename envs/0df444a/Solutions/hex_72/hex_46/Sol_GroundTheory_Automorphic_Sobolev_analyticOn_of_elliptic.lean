-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.analyticOn_of_elliptic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:18:56.438157+00:00
-- url     : https://prove2.me/submissions/e8d245e7-6397-4247-b739-8d2a1c195df2

import Mathlib
import Definitions.hex_1e.hex_cb.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoSeries
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
import Definitions.hex_97.hex_39.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoelliptic
import Theorems.hex_b9.hex_41.Thm_GroundTheory_Automorphic_Sobolev_analyticAt_of_elliptic_of_pos
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hA : ∀ α ∈ A, mabs α ≤ m) (ha : ∀ α ∈ A, AnalyticOn ℝ (a α) Ω)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → prinSymbol A a m x ξ ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hDu : ∀ x ∈ Ω, diffOp A a u x = 0) : AnalyticOn ℝ u Ω := by
  intro x₀ hx₀
  refine AnalyticAt.analyticWithinAt ?_
  rcases Nat.eq_zero_or_pos n with hn | hn
  ·
    subst hn
    have hpt : ∀ y : EuclideanSpace ℝ (Fin 0), y = x₀ := fun y ↦ by
      ext i; exact Fin.elim0 i
    exact (analyticAt_const (v := u x₀)).congr
      (Filter.Eventually.of_forall fun y ↦ by rw [hpt y])
  rcases Nat.eq_zero_or_pos m with hm | hm
  ·
    subst hm
    have hA0 : ∀ α ∈ A, ∀ i, α i = 0 := fun α hα i ↦ by
      have h := hA α hα
      have h0 : mabs α = 0 := Nat.le_zero.1 h
      exact (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ _)
    have hzero : ∀ x ∈ Ω, u x = 0 := by
      intro x hx
      set ξ₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
      have hξ₀ : ξ₀ ≠ 0 := by
        intro h
        have := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, hn⟩) h
        simp [ξ₀] at this
      have hs := hell x hx ξ₀ hξ₀
      have hmp : ∀ α ∈ A, mpow α ξ₀ = 1 := fun α hα ↦ by
        simp [mpow, hA0 α hα]
      have hfilt : A.filter (fun α ↦ mabs α = 0) = A :=
        Finset.filter_true_of_mem fun α hα ↦ Nat.le_zero.1 (hA α hα)
      have hsym : prinSymbol A a 0 x ξ₀ = ∑ α ∈ A, a α x := by
        simp only [prinSymbol, hfilt]
        exact Finset.sum_congr rfl fun α hα ↦ by rw [hmp α hα]; simp
      have hpd : ∀ α ∈ A, pderiv α u x = u x := by
        intro α hα
        have key : ∀ (j : ℕ), j = 0 → ∀ v : Fin j → EuclideanSpace ℝ (Fin n),
            iteratedFDeriv ℝ j u x v = u x := by
          rintro j rfl v
          simp
        exact key _ (Nat.le_zero.1 (hA α hα)) _
      have hD := hDu x hx
      simp only [diffOp] at hD
      rw [Finset.sum_congr rfl fun α hα ↦ by rw [hpd α hα], ← Finset.sum_mul] at hD
      rw [hsym] at hs
      exact (mul_eq_zero.1 hD).resolve_left hs
    refine (analyticAt_const (v := (0 : ℂ))).congr ?_
    filter_upwards [hΩ.mem_nhds hx₀] with y hy
    exact (hzero y hy).symm
  exact analyticAt_of_elliptic_of_pos hn hm hΩ hA ha hell hu hDu hx₀
end GroundTheory.Automorphic.Sobolev
