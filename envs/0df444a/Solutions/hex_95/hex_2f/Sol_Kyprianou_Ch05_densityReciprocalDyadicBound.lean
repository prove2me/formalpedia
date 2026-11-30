-- Prove2me | solution 1 for Kyprianou.Ch05.densityReciprocalDyadicBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:06:56.054104+00:00
-- url     : https://prove2.me/submissions/3c50c5a1-d4b4-4f26-9a7c-f3796f0975ff

import Mathlib
import Theorems.hex_3b.hex_9d.Thm_Kyprianou_Ch05_dyadicIncreasingPowerBound
open Set Kyprianou.Ch05
set_option autoImplicit false

/-- Transfer dyadic domination to reciprocal coordinates. -/
theorem solution
    (u : Real → Real) (delta q x y : Real)
    (hd : 0 < delta) (hq : 0 ≤ q) (hx : 0 < x)
    (hxd : x ≤ delta) (hy : 0 < y) (hy1 : y ≤ 1)
    (hn : ∀ z : Real, 0 < z → 0 ≤ u z)
    (hm : AntitoneOn u (Ioc 0 delta))
    (hhalf : ∀ z : Real, 0 < z → z ≤ delta →
      u (z/2) ≤ (2:Real)^q * u z) :
    u (x*y) ≤ (2/y)^q * u x := by
  let A := 1/delta
  let v : Real → Real := fun t => u (1/t)
  have hA : 0 < A := one_div_pos.mpr hd
  have hmem (t : Real) (ht : A ≤ t) : 1/t ∈ Ioc 0 delta := by
    have ht0 := hA.trans_le ht
    refine ⟨one_div_pos.mpr ht0, ?_⟩
    calc
      1/t ≤ 1/A := one_div_le_one_div_of_le hA ht
      _ = delta := by simp [A]
  have hv : MonotoneOn v (Ici A) := by
    intro a ha b hb hab
    exact hm (hmem b hb) (hmem a ha)
      (one_div_le_one_div_of_le (hA.trans_le ha) hab)
  have hvn (t : Real) (ht : A ≤ t) : 0 ≤ v t := hn _ (hmem t ht).1
  have hvd (t : Real) (ht : A ≤ t) : v (2*t) ≤ (2:Real)^q * v t := by
    have ht0 := hA.trans_le ht
    dsimp [v]
    rw [show 1/(2*t) = (1/t)/2 by field_simp]
    exact hhalf _ (hmem t ht).1 (hmem t ht).2
  have hbase : A ≤ 1/x := one_div_le_one_div_of_le hx hxd
  have hscale : 1 ≤ 1/y := (le_div_iff₀ hy).2 (by simpa using hy1)
  have h := dyadicIncreasingPowerBound v A q (1/x) (1/y)
    hA hq hbase hscale hvn hv hvd
  dsimp [v] at h
  rw [show 1 / ((1/y)*(1/x)) = x*y by field_simp [hx.ne',hy.ne']] at h
  simpa [div_eq_mul_inv] using h
