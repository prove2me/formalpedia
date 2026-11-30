-- Prove2me | solution 1 for PvsNP.version_space_cutoff_acceptance_mass_le
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T00:50:01.482932+00:00
-- url     : https://prove2.me/submissions/e52dcac5-ea7b-4643-8c36-1ac34631d752

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat

set_option autoImplicit false

/-- If fitting a fixed candidate gets harder over time, acceptance at
a data-dependent time can be charged to that candidate's fixed cutoff. -/
theorem solution {Seed Candidate : Type}
    [DecidableEq Seed] [DecidableEq Candidate]
    (seeds accepted : Finset Seed) (candidates : Finset Candidate)
    (weight : Seed → ℚ) (nonnegative : ∀ seed ∈ seeds, 0 ≤ weight seed)
    (fits : Seed → Candidate → ℕ → Bool) (cutoff : Candidate → ℕ)
    (contained : accepted ⊆ seeds)
    (persistsBack : ∀ seed candidate earlier later, earlier ≤ later →
      fits seed candidate later = true → fits seed candidate earlier = true)
    (hasWitness : ∀ seed ∈ accepted, ∃ candidate ∈ candidates,
      ∃ time, cutoff candidate ≤ time ∧ fits seed candidate time = true) :
    (∑ seed ∈ accepted, weight seed) ≤
      ∑ candidate ∈ candidates,
        ∑ seed ∈ seeds.filter (fun seed => fits seed candidate (cutoff candidate) = true),
          weight seed := by
  let charge (seed : Seed) (candidate : Candidate) : ℚ :=
    if fits seed candidate (cutoff candidate) = true then weight seed else 0
  have chargeNonnegative {seed : Seed} (member : seed ∈ seeds) (candidate : Candidate) :
      0 ≤ charge seed candidate := by
    dsimp [charge]
    split
    · exact nonnegative seed member
    · rfl
  have recovered : (seeds.filter fun seed => seed ∈ accepted) = accepted := by
    ext seed
    simp only [Finset.mem_filter]
    exact ⟨fun both => both.2, fun member => ⟨contained member, member⟩⟩
  calc
    (∑ seed ∈ accepted, weight seed) =
        ∑ seed ∈ seeds, if seed ∈ accepted then weight seed else 0 := by
      rw [← Finset.sum_filter, recovered]
    _ ≤ ∑ seed ∈ seeds, ∑ candidate ∈ candidates, charge seed candidate := by
      apply Finset.sum_le_sum
      intro seed member
      by_cases accepts : seed ∈ accepted
      · obtain ⟨candidate, candidateMember, time, eligible, fitLater⟩ := hasWitness seed accepts
        have fitsAtCutoff := persistsBack seed candidate (cutoff candidate) time eligible fitLater
        simpa only [if_pos accepts, charge, if_pos fitsAtCutoff] using
          (Finset.single_le_sum (fun c _ => chargeNonnegative member c) candidateMember)
      · simp only [if_neg accepts]
        exact Finset.sum_nonneg fun candidate _ => chargeNonnegative member candidate
    _ = ∑ candidate ∈ candidates, ∑ seed ∈ seeds, charge seed candidate := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro candidate _
      rw [Finset.sum_filter]
