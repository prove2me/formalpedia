-- Prove2me | solution 1 for MixedPB.mes_run_split_first_expensive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:14:27.992516+00:00
-- url     : https://prove2.me/submissions/30c2caf6-2854-44a3-8b0b-94f4d6fcb0cb

import Theorems.hex_1e.hex_aa.Thm_MixedPB_mes_step_payment_le_rate_mul_gain

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 ≤ μ q) (τ : ℝ)
    (s u : MESState n P) (h : MESRun I μ s u) :
    (∀ i, s.remaining i - u.remaining i ≤
        τ * (voterSatisfaction I μ i u.chosen - voterSatisfaction I μ i s.chosen)) ∨
    ∃ (t : MESState n P) (p : P) (ρ : ℝ), MESRun I μ s t ∧ MESRun I μ t u ∧
      MESSelects I μ t p ρ ∧ τ < ρ ∧
      ∀ i, s.remaining i - t.remaining i ≤
        τ * (voterSatisfaction I μ i t.chosen - voterSatisfaction I μ i s.chosen) := by
  induction h with
  | refl s => left; intro i; simp
  | step s t u p ρ hsel ht hrest ih =>
    by_cases hρ : τ < ρ
    · right
      exact ⟨s, p, ρ, MESRun.refl s, MESRun.step s t u p ρ hsel ht hrest, hsel, hρ,
        fun i => by simp⟩
    · replace hρ := not_lt.1 hρ
      have hstep : ∀ i, s.remaining i - t.remaining i ≤
          τ * (voterSatisfaction I μ i t.chosen - voterSatisfaction I μ i s.chosen) := by
        intro i
        subst ht
        have h1 := MixedPB.mes_step_payment_le_rate_mul_gain I μ s p ρ hsel i
        have hgain : 0 ≤ voterSatisfaction I μ i (mesNext I μ s p ρ).chosen -
            voterSatisfaction I μ i s.chosen := by
          have hp : p ∉ s.chosen := hsel.1.1
          simp only [voterSatisfaction, mesNext]
          rw [Finset.sum_insert hp]
          split_ifs <;> simp [hμ p]
        nlinarith
      rcases ih with hall | ⟨t', p', ρ', hrun, hrun', hsel', hlt, hsp⟩
      · left
        intro i
        have := hall i; have := hstep i
        linarith
      · right
        refine ⟨t', p', ρ', MESRun.step s t t' p ρ hsel ht hrun, hrun', hsel', hlt, fun i => ?_⟩
        have := hsp i; have := hstep i
        linarith
