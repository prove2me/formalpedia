-- Prove2me | solution 1 for NotCongruentOne.not_fermat_4_minus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:06:25.831385+00:00
-- url     : https://prove2.me/submissions/4884481c-43d6-4dab-8650-7ca0bd1765ef

import Mathlib
import Definitions.hex_67.hex_65.Def_BSDNotCongruentOne
import Theorems.hex_0e.hex_cb.Thm_NotCongruentOne_exists_minimal
import Theorems.hex_1b.hex_dc.Thm_NotCongruentOne_not_minimal

set_option autoImplicit true
open NotCongruentOne
namespace NotCongruentOne
theorem _root_.solution {x y z : ℤ} (hy : y ≠ 0) (hz : z ≠ 0) : x ^ 4 - y ^ 4 ≠ z ^ 2 := by
  intro h
  obtain ⟨x0, y0, z0, hm⟩ := exists_minimal ⟨hy, hz, h⟩
  exact not_minimal hm
end NotCongruentOne
