-- Prove2me | solution 1 for NullConeGravity.clock_admission_and_projected_density
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:09:39.656134+00:00
-- url     : https://prove2.me/submissions/29dd6d5c-65ff-405a-bcf1-30155fec6e26

import Theorems.hex_d4.hex_c7.Thm_NullConeGravity_strict_clock_admission_from_fidelity
import Theorems.hex_59.hex_65.Thm_NullConeGravity_rank_ones_and_projected_density_of_cyclic_seed
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Positivity

open InnerProductSpace
open scoped Topology

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H)
    (cyclic : DenseRange (fun a : A => (a : H →L[ℂ] H) ξ))
    (rankOneSeed : rankOne ℂ ξ ξ ∈ A)
    (window : Submodule ℂ H) [window.HasOrthogonalProjection]
    (Ω witness : H) (hΩ : ‖Ω‖ = 1) (hw : ‖witness‖ = 1)
    (energy : ℝ) (leakage : ‖windowᗮ.starProjection witness‖ ^ 2 ≤ energy)
    (strict : energy < ‖inner ℂ witness Ω‖ ^ 2) :
    let ψ := ((‖window.starProjection Ω‖ : ℂ)⁻¹) • window.starProjection Ω
    ‖ψ‖ = 1 ∧ ψ ∈ window ∧
    closure (Set.range (fun a : A => window.starProjection ((a : H →L[ℂ] H) ψ))) =
      (window : Set H) := by
  let P := window.starProjection
  let ψ := ((‖P Ω‖ : ℂ)⁻¹) • P Ω
  change ‖ψ‖ = 1 ∧ ψ ∈ window ∧ _
  obtain ⟨positive, lower⟩ :=
    NullConeGravity.strict_clock_admission_from_fidelity window Ω witness hΩ hw energy leakage strict
  have nonzero : P Ω ≠ 0 := by
    intro zeroProj
    change _ ≤ ‖P Ω‖ ^ 2 at lower
    rw [zeroProj, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at lower
    exact (not_le_of_gt (pow_pos positive _)) lower
  have normOne : ‖ψ‖ = 1 := by
    simp only [ψ, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr nonzero)
  have ψNonzero : ψ ≠ 0 := by
    intro hz
    simp [hz] at normOne
  refine ⟨normOne, window.smul_mem _ (window.starProjection_apply_mem Ω), ?_⟩
  have idempotent (v) : P (P v) = P v :=
    Submodule.starProjection_eq_self_iff.mpr (window.starProjection_apply_mem v)
  have dense := (NullConeGravity.rank_ones_and_projected_density_of_cyclic_seed A ξ cyclic rankOneSeed).2
    P idempotent ψ ψNonzero
  exact dense.trans (congrArg (fun U : Submodule ℂ H => (U : Set H)) window.range_starProjection)
