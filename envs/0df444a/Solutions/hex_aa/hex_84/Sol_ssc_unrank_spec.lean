-- Prove2me | solution 1 for ssc_unrank_spec
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:14.193094+00:00
-- url     : https://prove2.me/submissions/75226e08-b4a8-44a1-8043-6fb7b7b65d97

import Definitions.hex_ac.hex_0a.Def_SscSubsetCode


theorem solution (n k j : ℕ) :
    (∀ hj : j < n.choose k, ∃ S : Finset ℕ, Ssc.unrank n k j = some S ∧
      S ⊆ Finset.range n ∧ S.card = k ∧ Ssc.subsetRank n k S = j) ∧
    (n.choose k ≤ j → Ssc.unrank n k j = none) := by
  induction n generalizing k j with
  | zero =>
    cases k with
    | zero => by_cases h : j = 0 <;> simp [Ssc.unrank, Ssc.subsetRank, h] <;> omega
    | succ k => simp [Ssc.unrank]
  | succ n ih =>
    cases k with
    | zero => by_cases h : j = 0 <;> simp [Ssc.unrank, Ssc.subsetRank, h] <;> omega
    | succ k =>
      have pascal : (n+1).choose (k+1) = n.choose k + n.choose (k+1) := Nat.choose_succ_succ _ _
      by_cases low : j < n.choose (k+1)
      · obtain ⟨S, dec, below, size, rank⟩ := (ih (k+1) j).1 low
        have last : n ∉ S := fun h => (Nat.lt_irrefl n) (Finset.mem_range.mp (below h))
        refine ⟨fun _ => ⟨S, ?_, below.trans (Finset.range_mono (Nat.le_succ n)), size, ?_⟩, ?_⟩
        · simpa [Ssc.unrank, low] using dec
        · simpa [Ssc.subsetRank, last] using rank
        · rw [pascal]; omega
      · let j' := j-n.choose (k+1)
        obtain ⟨inside, outside⟩ := ih k j'
        constructor
        · intro hj
          rw [pascal] at hj
          obtain ⟨S, dec, below, size, rank⟩ := inside (by dsimp [j']; omega)
          have last : n ∉ S := fun h => (Nat.lt_irrefl n) (Finset.mem_range.mp (below h))
          refine ⟨insert n S, ?_, ?_, ?_, ?_⟩
          · simp [Ssc.unrank, low, ← show j' = j - n.choose (k+1) from rfl, dec]
          · exact Finset.insert_subset (by simp) (below.trans (Finset.range_mono (Nat.le_succ n)))
          · simp [last, size]
          · simp [Ssc.subsetRank, Finset.erase_insert last, rank, j']
            omega
        · intro hj
          rw [pascal] at hj
          have fail := outside (by dsimp [j']; omega)
          simp [Ssc.unrank, low, ← show j' = j - n.choose (k+1) from rfl, fail]
