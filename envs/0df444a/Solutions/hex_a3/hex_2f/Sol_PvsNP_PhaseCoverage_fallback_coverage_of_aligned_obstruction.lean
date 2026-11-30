-- Prove2me | solution 1 for PvsNP.PhaseCoverage.fallback_coverage_of_aligned_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T17:29:30.982993+00:00
-- url     : https://prove2.me/submissions/5cc0e940-8c74-4aff-84fa-963d24922850

import Mathlib

namespace PvsNPPhaseCoverage

/-- Every interval of length at least twice the block size contains a whole aligned block. -/
theorem aligned_block_inside {start length block : ℕ}
    (positive : 0 < block) (fits : 2 * block ≤ length) :
    ∃ index : ℕ, start ≤ index * block ∧ index * block + block ≤ start + length := by
  refine ⟨start / block + 1, ?_⟩
  have division : (start / block) * block + start % block = start := by
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div start block
  have remainder := Nat.mod_lt start positive
  rw [Nat.add_mul, Nat.one_mul]
  omega

end PvsNPPhaseCoverage

open PvsNPPhaseCoverage

/-- An aligned-block obstruction bounds the coverage of certified phases, even with a free
initial segment on every other phase. Each matching prefix can have one additional endpoint. -/
theorem solution {Phase : Type*} [Fintype Phase] [DecidableEq Phase]
    (target : ℕ → Bool) (predict : Phase → ℕ → Bool) (fast : Finset Phase)
    (start matched endpoint : Phase → ℕ) (total dim phaseCap freePrefix : ℕ)
    (partition : total = ∑ phase, (matched phase + endpoint phase))
    (budget : Fintype.card Phase ≤ phaseCap)
    (endpointBound : ∀ phase, endpoint phase ≤ 1)
    (agreement : ∀ phase address, start phase ≤ address →
      address < start phase + matched phase → predict phase address = target address)
    (obstruction : ∀ phase ∈ fast, ∀ index : ℕ,
      start phase ≤ index * 2 ^ dim →
      index * 2 ^ dim + 2 ^ dim ≤ start phase + matched phase →
      ∃ offset < 2 ^ dim,
        predict phase (index * 2 ^ dim + offset) ≠ target (index * 2 ^ dim + offset)) :
    total - phaseCap * max (2 ^ (dim + 1)) freePrefix ≤
      ∑ phase, if phase ∈ fast then 0 else matched phase + endpoint phase - freePrefix := by
  classical
  let block : ℕ := 2 ^ dim
  let waived : ℕ := max (2 ^ (dim + 1)) freePrefix
  let charge : Phase → ℕ := fun phase =>
    if phase ∈ fast then 0 else matched phase + endpoint phase - freePrefix
  have phaseBound (phase : Phase) (certified : phase ∈ fast) : matched phase < 2 * block := by
    by_contra! long
    obtain ⟨index, lower, upper⟩ := aligned_block_inside (start := start phase)
      (block := block) (by dsimp [block]; positivity) long
    obtain ⟨offset, offsetBound, mismatch⟩ := obstruction phase certified index lower upper
    exact mismatch (agreement phase (index * block + offset) (by omega) (by omega))
  have blockBound : 2 * block ≤ waived := by
    simp [block, waived, pow_succ, Nat.mul_comm]
  have freeBound : freePrefix ≤ waived := le_max_right _ _
  have perPhase (phase : Phase) : matched phase + endpoint phase ≤ charge phase + waived := by
    by_cases certified : phase ∈ fast
    · have short := phaseBound phase certified
      have finalBit := endpointBound phase
      simp only [charge, if_pos certified, Nat.zero_add]
      omega
    · simp only [charge, if_neg certified]
      omega
  have charged : total ≤ (∑ phase, charge phase) + phaseCap * waived := by
    calc
      total = ∑ phase, (matched phase + endpoint phase) := partition
      _ ≤ ∑ phase, (charge phase + waived) :=
        Finset.sum_le_sum (fun phase _ => perPhase phase)
      _ = (∑ phase, charge phase) + Fintype.card Phase * waived := by
        simp [Finset.sum_add_distrib]
      _ ≤ (∑ phase, charge phase) + phaseCap * waived :=
        Nat.add_le_add_left (Nat.mul_le_mul_right waived budget) _
  change total - phaseCap * waived ≤ ∑ phase, charge phase
  omega

