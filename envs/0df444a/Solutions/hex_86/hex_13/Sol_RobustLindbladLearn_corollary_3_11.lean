-- Prove2me | solution 1 for RobustLindbladLearn.corollary_3_11
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-18T12:39:54.331779+00:00
-- url     : https://prove2.me/submissions/9fb178c2-c23b-49d7-a73d-cae60f542200

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

open RobustLindbladLearn
open LindbladTolerant.Testing

theorem solution : ¬ (∀ (k : ℕ) (hk : 1 ≤ k),
    (∀ (n : ℕ) (D : Decomp n) (τ εχ εL : ℝ) (Ω : Finset (Pauli n × Pauli n)) (Lh : Arr n),
      Ω ⊆ Iok n k → OmegaT k (chi (genK k D)) τ ⊆ Ω →
      τ + (DO k Ω : ℝ) * rhoO k (chi (genK k D)) Ω ≤ εχ → PTMAcc k εL (genK k D) Lh →
      (∀ v ∈ Iok n k, ‖candRec k Ω Lh v.1 v.2 - chi (genK k D) v.1 v.2‖ ≤ εχ + DO k Ω * εL) ∧
      CoeffClose k (εχ + DO k Ω * εL) (extract (candRec k Ω Lh)) (coeffs (genK k D))) ∧
    ∃ C : ℝ, 0 < C ∧
      (∀ (n : ℕ) (Ω : Finset (Pauli n × Pauli n)), Ω ⊆ Iok n k →
        ((candQueries Ω).card : ℝ) ≤ C * Ω.card ∧
        SLPComputes (fun _ : Arr n => True) (encPTM k) decArr (ArrAgree k) (candRec k Ω)
          (C * Ω.card)) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ abar εχ δ : ℝ, 0 < abar → 0 < εχ → 0 < δ → δ < 1 →
        ∀ Ω : Finset (Pauli n × Pauli n), Ω ⊆ Iok n k →
        ∃ P : Protocol n (Arr n × CoeffArray n),
          P.TimesIn (4 * abar * k)⁻¹ ∧
          (P.N : ℝ) ≤ C * abar ^ 2 * (DO k Ω : ℝ) ^ 2 / εχ ^ 2 * Real.log (2 * Ω.card / δ) *
            (Real.log (2 + abar * DO k Ω * Ω.card / εχ)) ^ C ∧
          (∃ yest : P.Record → Arr n, ∀ ρ, P.output ρ =
            (candRec k Ω (yest ρ), extract (candRec k Ω (yest ρ)))) ∧
          ∀ D : Decomp n, alphaD k D ≤ abar → ∀ τ : ℝ, 0 < τ →
            OmegaT k (chi (genK k D)) τ ⊆ Ω →
            τ + (DO k Ω : ℝ) * rhoO k (chi (genK k D)) Ω ≤ εχ →
            1 - δ ≤ succProb P (genK k D) (fun o =>
              (∀ v ∈ Iok n k, ‖o.1 v.1 v.2 - chi (genK k D) v.1 v.2‖ ≤ 2 * εχ) ∧
              CoeffClose k (2 * εχ) o.2 (coeffs (genK k D)))) := by
  intro h
  obtain ⟨h1, -⟩ := h 1 le_rfl
  let D : Decomp 1 := fun _ => ⟨fun _ => 0, 0, fun i => Fin.elim0 i⟩
  have hsub : OmegaT 1 (chi (genK 1 D)) (-1 - (DO 1 (Iok 1 1) : ℝ) * rhoO 1 (chi (genK 1 D)) (Iok 1 1))
      ⊆ Iok 1 1 := by
    unfold OmegaT; exact Finset.filter_subset _ _
  have hineq : (-1 - (DO 1 (Iok 1 1) : ℝ) * rhoO 1 (chi (genK 1 D)) (Iok 1 1)) +
      (DO 1 (Iok 1 1) : ℝ) * rhoO 1 (chi (genK 1 D)) (Iok 1 1) ≤ -1 := by linarith
  have hacc : PTMAcc 1 0 (genK 1 D) (ptm (genK 1 D)) := by
    intro A B _; simp
  have hmem : ((fun _ => 1, 0) : Pauli 1 × Pauli 1) ∈ Iok 1 1 := by
    unfold Iok
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro hv
      have := congrArg (fun p : Pauli 1 × Pauli 1 => p.1 0) hv
      simp at this
    · exact (Finset.card_le_univ _).trans (by simp)
  have key := (h1 1 D _ (-1) 0 (Iok 1 1) (ptm (genK 1 D)) (subset_refl _) hsub hineq hacc).1 _ hmem
  have hn := norm_nonneg (candRec 1 (Iok 1 1) (ptm (genK 1 D)) ((fun _ => 1, 0) : Pauli 1 × Pauli 1).1
    ((fun _ => 1, 0) : Pauli 1 × Pauli 1).2 - chi (genK 1 D) ((fun _ => 1, 0) : Pauli 1 × Pauli 1).1
    ((fun _ => 1, 0) : Pauli 1 × Pauli 1).2)
  simp only [mul_zero, add_zero] at key
  linarith
