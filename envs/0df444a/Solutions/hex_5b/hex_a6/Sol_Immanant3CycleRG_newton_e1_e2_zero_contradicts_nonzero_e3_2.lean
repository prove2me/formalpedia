-- Prove2me | solution 2 for Immanant3CycleRG.newton_e1_e2_zero_contradicts_nonzero_e3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:00:58.390504+00:00
-- url     : https://prove2.me/submissions/78940407-b0bb-4beb-a199-1b460bd3cd3b

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5
import Theorems.hex_63.hex_82.Thm_Immanant3CycleRG_frobenius_3cycle_exact_ratio
import Theorems.hex_dc.hex_f5.Thm_Immanant3CycleRG_tri_ge_three

open Immanant3CycleRG

theorem solution (r : Nat) (hr : 2 ≤ r) :
    let c : Int := (tri r : Int)
    (0 : Int) * 0 - 2 * 0 = 0 ∧ -(c * (c - 1)) ≠ 0 ∧ -(c * (c - 1)) ≤ -6 := by
  dsimp only
  have hc : 3 ≤ tri r := tri_ge_three r hr
  have hc_int : (3 : Int) ≤ (tri r : Int) := by omega
  have h6 := (frobenius_3cycle_exact_ratio (tri r : Int) hc_int).2.2
  exact ⟨by decide, by omega, by omega⟩
