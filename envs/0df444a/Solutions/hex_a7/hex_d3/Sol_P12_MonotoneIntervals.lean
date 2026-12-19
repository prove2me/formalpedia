-- Prove2me | solution 1 for P12_MonotoneIntervals
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:23:03.486391+00:00
-- url     : https://prove2.me/submissions/a7195cff-c00d-42ab-845d-f47656d663a4

import Definitions.hex_08.hex_f1.Def_P12_MonotoneIntervalsModel

theorem solution : P12Intervals.Statement := by
  intro α _ _ _ L U
  constructor
  · rintro ⟨g, hg, hb⟩ i j hij
    exact le_trans (hb i).1 (le_trans (hg hij) (hb j).2)
  · intro h
    let below (j : α) : Finset α := Finset.univ.filter (fun i : α => i ≤ j)
    let g (j : α) : ℕ := (below j).sup L
    refine ⟨g, ?_, ?_⟩
    · intro i j hij
      apply Finset.sup_le
      intro v hv
      have hvi : v ≤ i := (Finset.mem_filter.mp hv).2
      have hvj : v ∈ below j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hvi hij⟩
      exact Finset.le_sup (f := L) hvj
    · intro j
      constructor
      · have hj : j ∈ below j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
        exact Finset.le_sup (f := L) hj
      · apply Finset.sup_le
        intro i hi
        exact h i j (Finset.mem_filter.mp hi).2
