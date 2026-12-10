-- Prove2me | solution 1 for ObliviousUnambiguousHierarchy.multi_length_loose_tower_exact_tightness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:41:02.861178+00:00
-- url     : https://prove2.me/submissions/1e7a346d-0f4f-4aea-9f92-be3234510423

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem solution (d h : Nat) :
    let N := d * (h + 1)
    (∀ (t : Nat) (ht : t < N), tightTowerState N t ⟨t, ht⟩ = false ∧
                  tightTowerState N (t + 1) ⟨t, ht⟩ = true) ∧
    (∀ R, (∀ k : Fin N, tightTowerState N R k = true) ↔ N ≤ R) := by
  intro N
  constructor
  · intro t ht
    simp [tightTowerState]
  · intro R
    constructor
    · intro hall
      by_cases hge : N ≤ R
      · exact hge
      · have hlt : R < N := Nat.lt_of_not_le hge
        have ht := hall ⟨R, hlt⟩
        simp [tightTowerState] at ht
    · intro hge k
      simp [tightTowerState]
      exact Nat.lt_of_lt_of_le k.isLt hge
