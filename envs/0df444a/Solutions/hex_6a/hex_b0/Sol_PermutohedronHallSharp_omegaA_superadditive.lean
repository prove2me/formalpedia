-- Prove2me | solution 1 for PermutohedronHallSharp.omegaA_superadditive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:30:00.249219+00:00
-- url     : https://prove2.me/submissions/80444a49-6c9b-4b26-9fb3-f19e248cc86e

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF
import Theorems.hex_71.hex_e7.Thm_PermutohedronHallSharp_omegaA_le_linear
import Theorems.hex_44.hex_3c.Thm_PermutohedronHallSharp_omegaA_mono
import Theorems.hex_78.hex_c9.Thm_PermutohedronHallSharp_omegaA_tail

open PermutohedronHallSharp

theorem solution (x y : Nat) (hx : x ≥ 1) (hy : y ≥ 1) :
    omegaA (x + y) ≥ omegaA x + omegaA y := by
  by_cases hx1 : x = 1
  · rw [hx1]
    have h1 : omegaA 1 = 0 := rfl
    rw [h1, Int.zero_add]
    exact omegaA_mono y (1 + y) hy (by omega)
  · by_cases hy1 : y = 1
    · rw [hy1]
      have h1 : omegaA 1 = 0 := rfl
      rw [h1, Int.add_zero]
      exact omegaA_mono x (x + 1) hx (by omega)
    · by_cases hsum : x + y ≥ 6
      · have hxy := omegaA_tail (x + y) hsum
        have hxl := omegaA_le_linear x hx
        have hyl := omegaA_le_linear y hy
        rw [hxy]
        simp only [Int.ofNat_eq_natCast] at hxl hyl ⊢
        omega
      · by_cases hx2 : x = 2
        · by_cases hy2 : y = 2
          · rw [hx2, hy2]; decide
          · have hy3 : y = 3 := by omega
            rw [hx2, hy3]; decide
        · have hx3 : x = 3 := by omega
          have hy2 : y = 2 := by omega
          rw [hx3, hy2]; decide
