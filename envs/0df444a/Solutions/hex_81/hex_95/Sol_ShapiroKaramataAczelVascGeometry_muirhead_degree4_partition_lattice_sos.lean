-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.muirhead_degree4_partition_lattice_sos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:14:08.252528+00:00
-- url     : https://prove2.me/submissions/99cc60ac-3fc6-43f8-9316-02272e279ae2

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let m400 := 2 * (x ^ 4 + y ^ 4 + z ^ 4);
    let m310 := x ^ 3 * y + x * y ^ 3 + y ^ 3 * z + y * z ^ 3 + z ^ 3 * x + z * x ^ 3;
    let m220 := 2 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2);
    let m211 := 2 * x * y * z * (x + y + z);
    m400 - m310 = (x ^ 2 + x * y + y ^ 2) * (x - y) ^ 2 + (y ^ 2 + y * z + z ^ 2) * (y - z) ^ 2
        + (z ^ 2 + z * x + x ^ 2) * (z - x) ^ 2 ∧
    m310 ≤ m400 ∧
    m310 - m220 = x * y * (x - y) ^ 2 + y * z * (y - z) ^ 2 + z * x * (z - x) ^ 2 ∧
    m220 ≤ m310 ∧
    m220 - m211 = x ^ 2 * (y - z) ^ 2 + y ^ 2 * (z - x) ^ 2 + z ^ 2 * (x - y) ^ 2 ∧
    m211 ≤ m220 := by
  have sq : ∀ t : Int, 0 ≤ t ^ 2 := by
    intro t
    have e : t ^ 2 = t * t := by grind
    rw [e]
    rcases Int.le_total 0 t with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  intro m400 m310 m220 m211
  have pxy := Int.mul_nonneg hx hy
  have pyz := Int.mul_nonneg hy hz
  have pzx := Int.mul_nonneg hz hx
  have a1 : 0 ≤ x ^ 2 + x * y + y ^ 2 := by have := sq x; have := sq y; omega
  have a2 : 0 ≤ y ^ 2 + y * z + z ^ 2 := by have := sq y; have := sq z; omega
  have a3 : 0 ≤ z ^ 2 + z * x + x ^ 2 := by have := sq z; have := sq x; omega
  have t1 := Int.mul_nonneg a1 (sq (x - y))
  have t2 := Int.mul_nonneg a2 (sq (y - z))
  have t3 := Int.mul_nonneg a3 (sq (z - x))
  have u1 := Int.mul_nonneg pxy (sq (x - y))
  have u2 := Int.mul_nonneg pyz (sq (y - z))
  have u3 := Int.mul_nonneg pzx (sq (z - x))
  have v1 := Int.mul_nonneg (sq x) (sq (y - z))
  have v2 := Int.mul_nonneg (sq y) (sq (z - x))
  have v3 := Int.mul_nonneg (sq z) (sq (x - y))
  have i1 : m400 - m310 = (x ^ 2 + x * y + y ^ 2) * (x - y) ^ 2 + (y ^ 2 + y * z + z ^ 2) * (y - z) ^ 2
        + (z ^ 2 + z * x + x ^ 2) * (z - x) ^ 2 := by grind
  have i2 : m310 - m220 = x * y * (x - y) ^ 2 + y * z * (y - z) ^ 2 + z * x * (z - x) ^ 2 := by grind
  have i3 : m220 - m211 = x ^ 2 * (y - z) ^ 2 + y ^ 2 * (z - x) ^ 2 + z ^ 2 * (x - y) ^ 2 := by grind
  refine ⟨i1, by omega, i2, by omega, i3, by omega⟩
