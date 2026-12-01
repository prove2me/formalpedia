-- Prove2me | solution 1 for NotCongruentOne.Sol.x_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:02:23.681033+00:00
-- url     : https://prove2.me/submissions/9354d921-aa4e-46ab-858c-6edb78e99824

import Mathlib
import Definitions.hex_67.hex_65.Def_BSDNotCongruentOne

set_option autoImplicit true
open NotCongruentOne
namespace NotCongruentOne
namespace Sol
theorem _root_.solution {x y z : ℤ} (h : Sol x y z) : x ≠ 0 := by
  rintro rfl
  have h1 : 0 < y ^ 4 := Even.pow_pos (by decide) h.1
  have h2 : 0 ≤ z ^ 2 := sq_nonneg z
  have := h.2.2
  nlinarith
end Sol
end NotCongruentOne
