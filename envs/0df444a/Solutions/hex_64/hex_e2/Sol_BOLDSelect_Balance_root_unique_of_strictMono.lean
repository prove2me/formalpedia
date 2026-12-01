-- Prove2me | solution 1 for BOLDSelect.Balance.root_unique_of_strictMono
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:30:53.60416+00:00
-- url     : https://prove2.me/submissions/450b8bba-6117-4ba6-9bb1-67b335003412

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_af.hex_02.Thm_BOLDSelect_Balance_root_spec

open MeasureTheory Filter Topology Set
open scoped ENNReal

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ) (Θ : Fin M → Set ℝ)
    (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (x y : Fin M) (hx : θ x ∈ Θ x) (hy : θ y ∈ Θ y) (hN : 0 < N x ∨ 0 < N y)
    (hSx : ∀ u ∈ uIcc (θ x) (θ y), ∀ v ∈ uIcc (θ x) (θ y), u < v →
      rateD Fam x u (θ x) < rateD Fam x v (θ x))
    (hSy : ∀ u ∈ uIcc (θ x) (θ y), ∀ v ∈ uIcc (θ x) (θ y), u < v →
      rateD Fam y u (θ y) < rateD Fam y v (θ y))
    (u : ℝ) (hu : u ∈ uIcc (θ x) (θ y))
    (heq : (N x : ℝ) * rateD Fam x u (θ x) + (N y : ℝ) * rateD Fam y u (θ y) = 0) :
    u = root Fam N θ x y := by
  have hdx : ∀ v ∈ uIcc (θ x) (θ y), (v, θ x) ∈ effDom Fam x := fun v hv =>
    hΘ.2.2 x y (θ x) hx (θ y) hy v hv
  have hdy : ∀ v ∈ uIcc (θ x) (θ y), (v, θ y) ∈ effDom Fam y := fun v hv =>
    hΘ.2.2 y x (θ y) hy (θ x) hx v (by rwa [uIcc_comm])
  obtain ⟨hrm, hreq⟩ := root_spec Fam N θ x y (hFam _ _) (hΘ.2.1 x _ hx).1 (hΘ.2.1 x _ hx).2
    (hFam _ _) (hΘ.2.1 y _ hy).1 (hΘ.2.1 y _ hy).2 hdx hdy
  set r := root Fam N θ x y
  have hNx : (0 : ℝ) ≤ N x := Nat.cast_nonneg _
  have hNy : (0 : ℝ) ≤ N y := Nat.cast_nonneg _
  -- strict increase of the left side of (10) between two points of the segment
  have key : ∀ p ∈ uIcc (θ x) (θ y), ∀ q ∈ uIcc (θ x) (θ y), p < q →
      (N x : ℝ) * rateD Fam x p (θ x) + (N y : ℝ) * rateD Fam y p (θ y) <
        (N x : ℝ) * rateD Fam x q (θ x) + (N y : ℝ) * rateD Fam y q (θ y) := by
    intro p hp q hq hpq
    have h1 := hSx p hp q hq hpq
    have h2 := hSy p hp q hq hpq
    rcases hN with h | h
    · have hN' : (0 : ℝ) < N x := by exact_mod_cast h
      have := mul_lt_mul_of_pos_left h1 hN'
      have := mul_le_mul_of_nonneg_left h2.le hNy
      linarith
    · have hN' : (0 : ℝ) < N y := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_left h1.le hNx
      have := mul_lt_mul_of_pos_left h2 hN'
      linarith
  rcases lt_trichotomy u r with h | h | h
  · have := key u hu r hrm h; linarith
  · exact h
  · have := key r hrm u hu h; linarith
