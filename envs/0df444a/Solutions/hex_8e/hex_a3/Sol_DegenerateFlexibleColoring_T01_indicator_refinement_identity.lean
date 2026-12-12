-- Prove2me | solution 1 for DegenerateFlexibleColoring.T01_indicator_refinement_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:46:13.590376+00:00
-- url     : https://prove2.me/submissions/f71e6019-7059-4db9-a464-3a8aba410127

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution (M num den : Nat) (hM : 1 ≤ M) (hle : num ≤ den) :
    M * num ≤ (M - 1) * num + den := by
  have hM1 : (M - 1) + 1 = M := by omega
  have h1 : M * num = (M - 1) * num + num := by
    calc M * num = ((M - 1) + 1) * num := by rw [hM1]
      _ = (M - 1) * num + 1 * num := Nat.add_mul (M - 1) 1 num
      _ = (M - 1) * num + num := by rw [Nat.one_mul]
  omega
