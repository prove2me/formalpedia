-- Prove2me | solution 1 for MixedPB.mes_outcome_cost_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:54:55.675272+00:00
-- url     : https://prove2.me/submissions/64978db6-a214-49f4-9e31-1f6a03f07aff

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace MixedPB
namespace MESBudget

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- One MES step conserves `c(chosen) + ∑ remaining` and keeps budgets nonnegative. -/
theorem step_inv (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P) (ρ : ℝ)
    (hsel : MESSelects I μ s p ρ) (hr : ∀ i, 0 ≤ s.remaining i) :
    costSet I (mesNext I μ s p ρ).chosen + ∑ i, (mesNext I μ s p ρ).remaining i =
        costSet I s.chosen + ∑ i, s.remaining i ∧
      ∀ i, 0 ≤ (mesNext I μ s p ρ).remaining i := by
  obtain ⟨⟨hp, -⟩, ⟨⟨-, hrate⟩, -⟩, -⟩ := hsel
  refine ⟨?_, fun i => ?_⟩
  · have h1 : costSet I (mesNext I μ s p ρ).chosen = I.cost p + costSet I s.chosen := by
      show ∑ q ∈ insert p s.chosen, I.cost q = _
      rw [Finset.sum_insert hp]
      rfl
    have h2 : ∑ i, (mesNext I μ s p ρ).remaining i =
        ∑ i, s.remaining i - ∑ i ∈ supporters I p, min (s.remaining i) (ρ * μ p) := by
      show ∑ i, (if i ∈ supporters I p then s.remaining i - min (s.remaining i) (ρ * μ p)
        else s.remaining i) = _
      have : ∀ i, (if i ∈ supporters I p then s.remaining i - min (s.remaining i) (ρ * μ p)
          else s.remaining i) =
          s.remaining i - (if i ∈ supporters I p then min (s.remaining i) (ρ * μ p) else 0) := by
        intro i; split_ifs <;> ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
      congr 2
      ext i
      simp
    rw [h1, h2, hrate]
    ring
  · show 0 ≤ (if i ∈ supporters I p then s.remaining i - min (s.remaining i) (ρ * μ p)
      else s.remaining i)
    split_ifs
    · linarith [min_le_left (s.remaining i) (ρ * μ p)]
    · exact hr i

theorem run_inv (I : Instance n P) (μ : P → ℝ) {s u : MESState n P} (h : MESRun I μ s u)
    (hr : ∀ i, 0 ≤ s.remaining i) :
    costSet I u.chosen + ∑ i, u.remaining i = costSet I s.chosen + ∑ i, s.remaining i ∧
      ∀ i, 0 ≤ u.remaining i := by
  induction h with
  | refl s => exact ⟨rfl, hr⟩
  | step s t u p ρ hsel ht _ ih =>
    subst ht
    obtain ⟨h1, h2⟩ := step_inv I μ s p ρ hsel hr
    obtain ⟨h3, h4⟩ := ih h2
    exact ⟨h3.trans h1, h4⟩

end MESBudget
end MixedPB

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (P₀ : Finset P) (b : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ b i) (Pstar : Finset P) (h : IsMESOutcome I μ P₀ b Pstar) :
    costSet I Pstar ≤ costSet I P₀ + ∑ i, b i := by
  obtain ⟨s, hrun, -, rfl⟩ := h
  obtain ⟨h1, h2⟩ := MixedPB.MESBudget.run_inv I μ hrun hb
  have : 0 ≤ ∑ i, s.remaining i := Finset.sum_nonneg fun i _ => h2 i
  simp only at h1
  linarith
