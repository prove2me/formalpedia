-- Prove2me | solution 1 for zeta5_irrational
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:56:22.574576+00:00
-- url     : https://prove2.me/submissions/b674208b-f0b0-47ea-9acf-1af2592b08e1

import Mathlib
import Theorems.hex_a4.hex_14.Thm_FCP_Zeta_irrational_zeta_five

theorem solution :
    Irrational (riemannZeta 5).re := by
  obtain ⟨x, hx, h⟩ := FCP.Zeta.irrational_zeta_five
  rw [h]
  simpa using hx
