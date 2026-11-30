-- Prove2me | solution 1 for PvsNP.AdaptiveEncodingDistance.source_card_mul_distance_le_total_certificates
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T18:58:05.94021+00:00
-- url     : https://prove2.me/submissions/c7203630-6bbb-4e8b-a19d-a28efa334c30

import Mathlib

namespace PvsNPAdaptiveEncodingDistance

theorem source_card_mul_distance_le_total_certificates
    {Input Output : Type*} [Fintype Input] [Fintype Output] [DecidableEq Input]
    (encode : (Input → Bool) → Output → Bool) (base : Input → Bool)
    (reads : Output → Finset Input) (distance : ℕ)
    (determines : ∀ j other, (∀ i ∈ reads j, base i = other i) → encode base j = encode other j)
    (separated : ∀ i : Input,
      distance ≤ (Finset.univ.filter fun j =>
        encode base j ≠ encode (Function.update base i (!base i)) j).card) :
    Fintype.card Input * distance ≤ ∑ j : Output, (reads j).card := by
  classical
  have needsRead (i : Input) (j : Output) (different :
      encode base j ≠ encode (Function.update base i (!base i)) j) :
      i ∈ reads j := by
    by_contra missed
    apply different
    apply determines
    intro coordinate found
    have distinct : coordinate ≠ i := fun eq => missed (eq ▸ found)
    rw [Function.update_of_ne distinct]
  have readCount (i : Input) : distance ≤ (Finset.univ.filter (fun j => i ∈ reads j)).card :=
    (separated i).trans (Finset.card_le_card fun j found =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, needsRead i j (Finset.mem_filter.mp found).2⟩)
  calc
    _ = ∑ _i : Input, distance := by simp
    _ ≤ ∑ i : Input, (Finset.univ.filter (fun j => i ∈ reads j)).card :=
      Finset.sum_le_sum fun i _ => readCount i
    _ = ∑ i : Input, ∑ j : Output, if i ∈ reads j then 1 else (0 : ℕ) := by
      simp
    _ = ∑ j : Output, ∑ i : Input, if i ∈ reads j then 1 else (0 : ℕ) :=
      Finset.sum_comm
    _ = _ := by simp


end PvsNPAdaptiveEncodingDistance

theorem solution
    {Input Output : Type*} [Fintype Input] [Fintype Output] [DecidableEq Input]
    (encode : (Input → Bool) → Output → Bool) (base : Input → Bool)
    (reads : Output → Finset Input) (distance : ℕ)
    (determines : ∀ j other, (∀ i ∈ reads j, base i = other i) → encode base j = encode other j)
    (separated : ∀ i : Input,
      distance ≤ (Finset.univ.filter fun j =>
        encode base j ≠ encode (Function.update base i (!base i)) j).card) :
    Fintype.card Input * distance ≤ ∑ j : Output, (reads j).card := by
  exact PvsNPAdaptiveEncodingDistance.source_card_mul_distance_le_total_certificates
    encode base reads distance determines separated
