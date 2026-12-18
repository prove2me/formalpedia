-- Prove2me | solution 1 for MixedPB.least_mes_rate_le_of_group_funds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:53:47.065736+00:00
-- url     : https://prove2.me/submissions/f374aa8a-a6f4-4ee6-98af-9d0ecd4bc33e

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB
namespace LRLemma

open scoped BigOperators

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- If supporters can pay `c(p)` at per-unit rate `x`, some MES rate for `p` lies in `[0, x]`. -/
theorem core_exists_rate_le (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P) (x : ℝ)
    (hx : 0 ≤ x) (hr : ∀ i, 0 ≤ s.remaining i)
    (hf : I.cost p ≤ ∑ i ∈ supporters I p, min (s.remaining i) (x * μ p)) :
    ∃ ρ, ρ ≤ x ∧ MESRate I μ s p ρ := by
  have hc : ContinuousOn (fun ρ : ℝ => ∑ i ∈ supporters I p, min (s.remaining i) (ρ * μ p))
      (Set.Icc 0 x) := by
    apply Continuous.continuousOn
    exact continuous_finsetSum _ (fun i _ => continuous_const.min
      (continuous_id.mul continuous_const))
  have h0 : (fun ρ : ℝ => ∑ i ∈ supporters I p, min (s.remaining i) (ρ * μ p)) 0 ≤ I.cost p := by
    have : ∀ i ∈ supporters I p, min (s.remaining i) (0 * μ p) = 0 := by
      intro i _; rw [zero_mul]; exact min_eq_right (hr i)
    simp only
    rw [Finset.sum_congr rfl this, Finset.sum_const_zero]
    exact (I.cost_pos p).le
  obtain ⟨ρ, ⟨h1, h2⟩, h3⟩ := intermediate_value_Icc hx hc ⟨h0, hf⟩
  exact ⟨ρ, h2, h1, h3⟩

/-- Existence of the least MES rate, bounded by any rate at which supporters can pay. -/
theorem core_exists_least_rate_le (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P)
    (x : ℝ) (hx : 0 ≤ x) (hr : ∀ i, 0 ≤ s.remaining i)
    (hf : I.cost p ≤ ∑ i ∈ supporters I p, min (s.remaining i) (x * μ p)) :
    ∃ σ, IsLeastMESRate I μ s p σ ∧ σ ≤ x := by
  obtain ⟨ρ0, hle, hrate⟩ := core_exists_rate_le I μ s p x hx hr hf
  set S : Set ℝ := {ρ | MESRate I μ s p ρ} with hS
  have hne : S.Nonempty := ⟨ρ0, hrate⟩
  have hbdd : BddBelow S := ⟨0, fun ρ h => h.1⟩
  have hclosed : IsClosed S := by
    have : S = {ρ : ℝ | 0 ≤ ρ} ∩
        (fun ρ : ℝ => ∑ i ∈ supporters I p, min (s.remaining i) (ρ * μ p)) ⁻¹' {I.cost p} := by
      ext ρ; simp [hS, MESRate]
    rw [this]
    refine (isClosed_le continuous_const continuous_id).inter (isClosed_singleton.preimage ?_)
    exact continuous_finsetSum _ (fun i _ => continuous_const.min
      (continuous_id.mul continuous_const))
  refine ⟨sInf S, ⟨hclosed.csInf_mem hne hbdd, fun q hq => csInf_le hbdd hq⟩, ?_⟩
  exact (csInf_le hbdd hrate).trans hle

end LRLemma
end MixedPB

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P) (hμ : 0 ≤ μ p)
    (hr : ∀ i, 0 ≤ s.remaining i) (N' : Finset (Fin n)) (hN' : N' ⊆ supporters I p)
    (τ : ℝ) (hτ : 0 ≤ τ) (hfund : ∀ i ∈ N', τ * μ p ≤ s.remaining i)
    (hcost : I.cost p ≤ (N'.card : ℝ) * (τ * μ p)) :
    ∃ σ, IsLeastMESRate I μ s p σ ∧ σ ≤ τ := by
  apply MixedPB.LRLemma.core_exists_least_rate_le I μ s p τ hτ hr
  have h1 : ∑ i ∈ N', min (s.remaining i) (τ * μ p) = (N'.card : ℝ) * (τ * μ p) := by
    rw [Finset.sum_congr rfl fun i hi => min_eq_right (hfund i hi), Finset.sum_const,
      nsmul_eq_mul]
  have h2 : ∑ i ∈ N', min (s.remaining i) (τ * μ p) ≤
      ∑ i ∈ supporters I p, min (s.remaining i) (τ * μ p) :=
    Finset.sum_le_sum_of_subset_of_nonneg hN' fun i _ _ => le_min (hr i) (mul_nonneg hτ hμ)
  linarith
