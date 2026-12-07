-- Prove2me | solution 1 for Kyprianou.Ch10.Round9.exponential_killing_from_killed_exponent
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T16:44:43.711814+00:00
-- url     : https://prove2.me/submissions/b3d062ca-4e0f-44b2-a0a3-345cd0d4fb86

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The zero-parameter killed Levy Laplace exponent is the exponential survival law of the killing time. -/
theorem solution :
    ∀ {Ω : Type*} [MeasurableSpace Ω]
      (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
        (kill : Ω → Kyprianou.Ch10.Mass)
        (T : Kyprianou.Ch10.Mechanism.Parameters),
      (∀ t : Kyprianou.Ch10.Time,
        MeasurableSet {ω | (t : Kyprianou.Ch10.Mass) < kill ω}) →
      Kyprianou.Ch10.HasKilledLaplaceExponent X kill T →
      ∀ x : ℝ,
        Kyprianou.Ch10.Killing.HasExponentialKilling
          (X.law x) kill T.killing := by
  intro Ω _ X kill T hmeas hL x t
  have hpsi : Kyprianou.Ch10.Mechanism.psi T 0 = -(T.killing : ℝ) := by
    simp [Kyprianou.Ch10.Mechanism.psi, Kyprianou.Ch10.Mechanism.jumpIntegrand]
  have h0 := hL x t 0
  rw [hpsi] at h0
  have hexp : ((t : ℝ) * -(T.killing : ℝ)) = -((T.killing : ℝ) * (t : ℝ)) := by
    ring
  rw [hexp] at h0
  have hpoint : ∀ ω : Ω,
      (if (t : Kyprianou.Ch10.Mass) < kill ω then
        ENNReal.ofReal
          (Real.exp (-((0 : Kyprianou.Ch10.Time) : ℝ) * (X.path t ω - x)))
        else (0 : Kyprianou.Ch10.Mass)) =
      (if (t : Kyprianou.Ch10.Mass) < kill ω then
        (1 : Kyprianou.Ch10.Mass) else 0) := by
    intro ω
    by_cases h : (t : Kyprianou.Ch10.Mass) < kill ω
    · simp [h]
    · simp [h]
  have h0' : (∫⁻ ω, (if (t : Kyprianou.Ch10.Mass) < kill ω then
          (1 : Kyprianou.Ch10.Mass) else 0) ∂ X.law x) =
        ENNReal.ofReal (Real.exp (-((T.killing : ℝ) * (t : ℝ)))) := by
    rw [← MeasureTheory.lintegral_congr hpoint]
    simpa using h0
  have hconv :
      (∫⁻ ω, (if (t : Kyprianou.Ch10.Mass) < kill ω then
          (1 : Kyprianou.Ch10.Mass) else 0) ∂ X.law x) =
        (X.law x) {ω | (t : Kyprianou.Ch10.Mass) < kill ω} := by
    have hh : (∫⁻ ω, ({ω | (t : Kyprianou.Ch10.Mass) < kill ω}).indicator
          (fun _ => (1 : Kyprianou.Ch10.Mass)) ω ∂ X.law x) =
        (X.law x) {ω | (t : Kyprianou.Ch10.Mass) < kill ω} := by
      have h1 : (∫⁻ ω, ({ω | (t : Kyprianou.Ch10.Mass) < kill ω}).indicator
          (fun _ => (1 : Kyprianou.Ch10.Mass)) ω ∂ X.law x) =
          (1 : Kyprianou.Ch10.Mass) * (X.law x) {ω | (t : Kyprianou.Ch10.Mass) < kill ω} :=
        MeasureTheory.lintegral_indicator_const (hmeas t) (1 : Kyprianou.Ch10.Mass)
      simpa using h1
    have hset : (fun ω => if (t : Kyprianou.Ch10.Mass) < kill ω then
          (1 : Kyprianou.Ch10.Mass) else 0) =
        (fun ω => ({ω | (t : Kyprianou.Ch10.Mass) < kill ω}).indicator
          (fun _ => (1 : Kyprianou.Ch10.Mass)) ω) := by
      funext ω
      simp [Set.indicator]
    rw [hset]
    exact hh
  rw [hconv] at h0'
  exact h0'
