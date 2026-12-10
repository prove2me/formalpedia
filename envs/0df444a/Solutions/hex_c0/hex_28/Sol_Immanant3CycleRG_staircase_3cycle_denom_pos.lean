-- Prove2me | solution 1 for Immanant3CycleRG.staircase_3cycle_denom_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:56:55.428544+00:00
-- url     : https://prove2.me/submissions/2e2bd38c-e7f1-41c7-b4e1-cbbd1351790b

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5
import Theorems.hex_dc.hex_f5.Thm_Immanant3CycleRG_tri_ge_three
import Theorems.hex_94.hex_12.Thm_Immanant3CycleRG_two_mul_tri

open Immanant3CycleRG

theorem solution (r : Nat) (hr : 2 ≤ r) :
    2 * tri r - 4 = r * r + r - 4 ∧ 2 ≤ 2 * tri r - 4 := by
  have h2 := two_mul_tri r
  have hmul : r * (r + 1) = r * r + r := Nat.mul_succ r r
  have h3 := tri_ge_three r hr
  exact ⟨by omega, by omega⟩
