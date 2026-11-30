-- Prove2me | solution 1 for SigRoute.lemma_11_forgery
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-29T12:22:31.876209+00:00
-- url     : https://prove2.me/submissions/d01fe436-3e1a-4319-b1c6-a707a4796a47

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Linarith
import Definitions.hex_2b.hex_85.Def_SigRoute_IsRoutedRun
import Definitions.hex_56.hex_02.Def_SigRoute_ArmSound
import Definitions.hex_59.hex_e2.Def_SigRoute_SignalSystem

open MeasureTheory SigRoute

private theorem accepted_view_of_route_A {W : Type*} {k : ℕ} (S : SignalSystem W k)
    (acc₀ : Set W) (hσ₁ : S.IsCorrectnessSignal acc₀) (hgate : 1 - S.θ < S.w 0)
    {v : W} (hA : S.route v = Arm.A) : v ∈ acc₀ := by
  classical
  by_contra hreject
  have hzero : S.sig v 0 = 0 := by simp [hσ₁ v, hreject]
  have hrest : (∑ i : Fin k, S.w i.succ * S.sig v i.succ) ≤ ∑ i : Fin k, S.w i.succ :=
    Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (S.w_nonneg _) (S.sig_mem v _).2
  have hweights := S.w_sum
  rw [Fin.sum_univ_succ] at hweights
  have hbelow : S.score v < S.θ := by
    rw [SignalSystem.score, Fin.sum_univ_succ, hzero, mul_zero, zero_add]
    linarith
  simp [SignalSystem.route, not_le.mpr hbelow] at hA

theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (G : ℕ → MeasurableSpace Ω)
    (ρ : ℕ → Ω → Arm) (a : ℕ → Ω → Bool) (hrun : IsRoutedRun F G ρ a) (N : ℕ)
    {W : Type*} [MeasurableSpace W] {k : ℕ} (S : SignalSystem W k) (acc₀ : Set W)
    (hacc₀ : MeasurableSet acc₀) (hσ₁ : S.IsCorrectnessSignal acc₀)
    (ν : ℕ → Ω → W) (hν : ∀ j, Measurable[G j] (ν j))
    (hroute : ∀ j, ρ j = fun ω => S.route (ν j ω))
    (hgate : 1 - S.θ < S.w 0) (ε₀ : ℝ)
    (hH0 : ∀ j < N, ∀ᵐ ω ∂μ, condProb μ (F j) {ω | S.sig (ν j ω) 0 = 1} ω ≤ ε₀) :
    ForgeryBound μ F ρ N ε₀ := by
  classical
  intro j hj
  let R : Set Ω := {ω | ρ j ω = Arm.A}
  let C : Set Ω := {ω | S.sig (ν j ω) 0 = 1}
  have hsignal (v : W) : S.sig v 0 = 1 ↔ v ∈ acc₀ := by
    rw [hσ₁ v]
    by_cases hv : v ∈ acc₀ <;> simp [hv]
  have hsub : R ⊆ C := by
    intro ω hω
    apply (hsignal (ν j ω)).2
    apply accepted_view_of_route_A S acc₀ hσ₁ hgate
    change ρ j ω = Arm.A at hω
    simpa only [hroute j] using hω
  have hG : G j ≤ m := (hrun.G_le_F j).trans (F.le _)
  have hR : MeasurableSet R :=
    (measurableSet_singleton Arm.A).preimage ((hrun.route_measurable j).mono hG le_rfl)
  have hC : MeasurableSet C := by
    have heq : C = (ν j) ⁻¹' acc₀ := Set.ext fun ω => hsignal (ν j ω)
    rw [heq]
    exact hacc₀.preimage ((hν j).mono hG le_rfl)
  have hmono : condProb μ (F j) R ≤ᵐ[μ] condProb μ (F j) C := by
    unfold condProb
    apply condExp_mono
    · exact (integrable_const (1 : ℝ)).indicator hR
    · exact (integrable_const (1 : ℝ)).indicator hC
    · apply Filter.Eventually.of_forall
      intro ω
      by_cases hr : ω ∈ R
      · simp [hr, hsub hr]
      · by_cases hc : ω ∈ C <;> simp [hr, hc]
  exact hmono.trans (hH0 j hj)
