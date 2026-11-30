-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.avoid_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:19:36.219631+00:00
-- url     : https://prove2.me/submissions/a2645068-3f4d-44af-8df9-1f966752cb64

import Mathlib
set_option autoImplicit false
theorem solution (A W : Finset ℤ) (m : ℕ) :
    ((A.powersetCard m).filter (fun R => Disjoint R W)).card = (A \ W).card.choose m := by
  rw [← Finset.card_powersetCard]
  congr 1
  ext R
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hRA, hc⟩, hd⟩
    refine ⟨?_, hc⟩
    intro x hx
    rw [Finset.mem_sdiff]
    exact ⟨hRA hx, Finset.disjoint_left.mp hd hx⟩
  · rintro ⟨hR, hc⟩
    refine ⟨⟨hR.trans Finset.sdiff_subset, hc⟩, ?_⟩
    rw [Finset.disjoint_left]
    intro x hx
    exact (Finset.mem_sdiff.mp (hR hx)).2
