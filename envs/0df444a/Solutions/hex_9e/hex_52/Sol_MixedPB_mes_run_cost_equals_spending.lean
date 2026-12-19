-- Prove2me | solution 1 for MixedPB.mes_run_cost_equals_spending
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:55:08.241971+00:00
-- url     : https://prove2.me/submissions/02886e89-a29d-4078-9f78-4ced9ffe8c28

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB
namespace MESCost

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma step_spent (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P) (ρ : ℝ)
    (hsel : MESSelects I μ s p ρ) :
    ∑ i, (s.remaining i - (mesNext I μ s p ρ).remaining i) = I.cost p := by
  have hrate := hsel.2.1.1.2
  rw [← hrate, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ supporters I p)]
  have h1 : ∑ i ∈ Finset.univ.filter (· ∈ supporters I p),
      (s.remaining i - (mesNext I μ s p ρ).remaining i) =
      ∑ i ∈ supporters I p, min (s.remaining i) (ρ * μ p) := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    apply Finset.sum_congr rfl
    intro i hi
    simp [mesNext, hi]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ i ∈ supporters I p),
      (s.remaining i - (mesNext I μ s p ρ).remaining i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_filter] at hi
    simp [mesNext, hi.2]
  rw [h1, h2, add_zero]

lemma step_nonneg (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P) (ρ : ℝ)
    (hs : ∀ i, 0 ≤ s.remaining i) : ∀ i, 0 ≤ (mesNext I μ s p ρ).remaining i := by
  intro i
  simp only [mesNext]
  split_ifs
  · linarith [min_le_left (s.remaining i) (ρ * μ p)]
  · exact hs i

lemma run_identity (I : Instance n P) (μ : P → ℝ) {s u : MESState n P} (h : MESRun I μ s u) :
    costSet I u.chosen = costSet I s.chosen + ∑ i, (s.remaining i - u.remaining i) ∧
    ((∀ i, 0 ≤ s.remaining i) → ∀ i, 0 ≤ u.remaining i) := by
  induction h with
  | refl s => exact ⟨by simp, fun h => h⟩
  | step s t u p ρ hsel ht _ ih =>
    subst ht
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, fun hs => ih2 (step_nonneg I μ s p ρ hs)⟩
    have hp : p ∉ s.chosen := hsel.1.1
    have hc : costSet I (mesNext I μ s p ρ).chosen = costSet I s.chosen + I.cost p := by
      simp only [mesNext, costSet]
      rw [Finset.sum_insert hp, add_comm]
    rw [ih1, hc, ← step_spent I μ s p ρ hsel]
    have : ∀ i, s.remaining i - u.remaining i =
        (s.remaining i - (mesNext I μ s p ρ).remaining i) +
          ((mesNext I μ s p ρ).remaining i - u.remaining i) := fun i => by ring
    simp_rw [this, Finset.sum_add_distrib]
    ring

end MESCost
end MixedPB

open MixedPB MixedPB.MESCost in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) :
    (∀ s u : MESState n P, MESRun I μ s u →
      costSet I u.chosen = costSet I s.chosen + ∑ i, (s.remaining i - u.remaining i) ∧
      ((∀ i, 0 ≤ s.remaining i) → ∀ i, 0 ≤ u.remaining i)) ∧
    (∀ (P₀ : Finset P) (b : Fin n → ℝ) (Q : Finset P), (∀ i, 0 ≤ b i) →
      IsMESOutcome I μ P₀ b Q → costSet I Q ≤ costSet I P₀ + ∑ i, b i) := by
  refine ⟨fun s u h => run_identity I μ h, ?_⟩
  rintro P₀ b Q hb ⟨u, hrun, -, rfl⟩
  obtain ⟨h1, h2⟩ := run_identity I μ hrun
  have hu := h2 hb
  rw [h1]
  simp only
  have : ∑ i, (b i - u.remaining i) ≤ ∑ i, b i :=
    Finset.sum_le_sum fun i _ => by linarith [hu i]
  linarith
