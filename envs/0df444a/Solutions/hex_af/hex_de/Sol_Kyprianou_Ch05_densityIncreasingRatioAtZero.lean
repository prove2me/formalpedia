-- Prove2me | solution 1 for Kyprianou.Ch05.densityIncreasingRatioAtZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:06:45.915228+00:00
-- url     : https://prove2.me/submissions/df1bc4be-8723-4504-a8dc-72f6adb349d0

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
open Set
set_option autoImplicit false

/-- Increasing densities have unit domination. -/
theorem solution
    (u : Real → Real) (delta x y : Real)
    (hx : 0 < x) (hxd : x ≤ delta) (hy : 0 < y) (hy1 : y ≤ 1)
    (hm : MonotoneOn u (Ioc 0 delta)) (hu : 0 < u x) :
    u (x*y)/u x ≤ 1 := by
  have hxy : x*y ≤ x := by nlinarith
  have hmem : x*y ∈ Ioc 0 delta := ⟨mul_pos hx hy,hxy.trans hxd⟩
  exact (div_le_iff₀ hu).2 (by simpa using hm hmem ⟨hx,hxd⟩ hxy)
