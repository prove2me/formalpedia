-- Prove2me | solution 1 for ssc_ranked_subsets
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:04.475568+00:00
-- url     : https://prove2.me/submissions/133d8c36-79be-4bad-b7cd-da27136f40fb

import Definitions.hex_ac.hex_0a.Def_SscSubsetCode


theorem solution (n k : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range n) (hk : S.card = k) :
    Ssc.subsetRank n k S < n.choose k ∧ Ssc.unrank n k (Ssc.subsetRank n k S) = some S := by
  induction n generalizing k S with
  | zero =>
    have empty : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst S
    simp at hk
    subst k
    simp [Ssc.subsetRank, Ssc.unrank]
  | succ n ih =>
    cases k with
    | zero =>
      have empty := Finset.card_eq_zero.mp hk
      subst S
      simp [Ssc.subsetRank, Ssc.unrank]
    | succ k =>
      have pascal : (n+1).choose (k+1) = n.choose k + n.choose (k+1) := Nat.choose_succ_succ _ _
      by_cases last : n ∈ S
      · have below : S.erase n ⊆ Finset.range n := by
          intro i hi
          obtain ⟨diff, ins⟩ := Finset.mem_erase.mp hi
          have := Finset.mem_range.mp (hS ins)
          exact Finset.mem_range.mpr (by omega)
        have size : (S.erase n).card = k := by rw [Finset.card_erase_of_mem last, hk]; omega
        obtain ⟨bound, dec⟩ := ih k _ below size
        simp only [Ssc.subsetRank, if_pos last]
        constructor
        · rw [pascal]
          omega
        · rw [Ssc.unrank, if_neg (by omega), Nat.add_sub_cancel_left, dec]
          simp [Finset.insert_erase last]
      · have below : S ⊆ Finset.range n := by
          intro i hi
          have above := Finset.mem_range.mp (hS hi)
          have diff : i ≠ n := fun eq => last (eq ▸ hi)
          exact Finset.mem_range.mpr (by omega)
        obtain ⟨bound, dec⟩ := ih (k+1) S below hk
        simp only [Ssc.subsetRank, if_neg last]
        exact ⟨by rw [pascal]; omega, by rwa [Ssc.unrank, if_pos bound]⟩
