-- Prove2me | solution 1 for DegenerateFlexibleColoring.T11_G2_max_one_of_four_requests
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:48:44.274976+00:00
-- url     : https://prove2.me/submissions/0838208b-af03-4c65-a7b3-1eaafeb1207b

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution
    (c0 c1 c2 c3 c4 c5 c6 : Fin 4)
    (hL0 : c0.val ≠ 3) (hL1 : c1.val ≠ 2) (hL2 : c2.val ≠ 2)
    (hL3 : c3.val ≠ 1) (hL4 : c4.val ≠ 1) (hL5 : c5.val ≠ 1) (hL6 : c6.val ≠ 2)
    (e01 : c0 ≠ c1) (e02 : c0 ≠ c2) (e04 : c0 ≠ c4) (e05 : c0 ≠ c5)
    (e12 : c1 ≠ c2) (e13 : c1 ≠ c3) (e23 : c2 ≠ c3)
    (e34 : c3 ≠ c4) (e45 : c4 ≠ c5) (e46 : c4 ≠ c6) (e56 : c5 ≠ c6) :
    (if c0.val = 0 then 1 else 0) + (if c3.val = 3 then 1 else 0) +
    (if c5.val = 0 then 1 else 0) + (if c6.val = 3 then 1 else 0) ≤ 1 := by
  have v0 := c0.isLt; have v1 := c1.isLt; have v2 := c2.isLt
  have v3 := c3.isLt; have v4 := c4.isLt; have v5 := c5.isLt; have v6 := c6.isLt
  have n01 : c0.val ≠ c1.val := fun h => e01 (Fin.ext h)
  have n02 : c0.val ≠ c2.val := fun h => e02 (Fin.ext h)
  have n04 : c0.val ≠ c4.val := fun h => e04 (Fin.ext h)
  have n05 : c0.val ≠ c5.val := fun h => e05 (Fin.ext h)
  have n12 : c1.val ≠ c2.val := fun h => e12 (Fin.ext h)
  have n13 : c1.val ≠ c3.val := fun h => e13 (Fin.ext h)
  have n23 : c2.val ≠ c3.val := fun h => e23 (Fin.ext h)
  have n34 : c3.val ≠ c4.val := fun h => e34 (Fin.ext h)
  have n45 : c4.val ≠ c5.val := fun h => e45 (Fin.ext h)
  have n46 : c4.val ≠ c6.val := fun h => e46 (Fin.ext h)
  have n56 : c5.val ≠ c6.val := fun h => e56 (Fin.ext h)
  have p03 : ¬(c0.val = 0 ∧ c3.val = 3) := by intro ⟨_, _⟩; omega
  have p05 : ¬(c0.val = 0 ∧ c5.val = 0) := by intro ⟨_, _⟩; omega
  have p06 : ¬(c0.val = 0 ∧ c6.val = 3) := by intro ⟨_, _⟩; omega
  have p35 : ¬(c3.val = 3 ∧ c5.val = 0) := by intro ⟨_, _⟩; omega
  have p36 : ¬(c3.val = 3 ∧ c6.val = 3) := by
    intro ⟨h3, h6⟩
    have hc45 : (c4.val = 0 ∧ c5.val = 2) ∨ (c4.val = 2 ∧ c5.val = 0) := by omega
    rcases hc45 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have p56 : ¬(c5.val = 0 ∧ c6.val = 3) := by
    intro ⟨h5, h6⟩
    have hc0 : c0.val = 1 := by omega
    have hc3 : c3.val = 0 ∨ c3.val = 3 := by omega
    rcases hc3 with _ | _ <;> omega
  by_cases h0 : c0.val = 0 <;> by_cases h3 : c3.val = 3 <;>
    by_cases h5 : c5.val = 0 <;> by_cases h6 : c6.val = 3 <;> simp_all
