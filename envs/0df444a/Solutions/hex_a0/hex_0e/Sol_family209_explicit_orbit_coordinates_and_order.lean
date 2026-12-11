-- Prove2me | solution 1 for family209_explicit_orbit_coordinates_and_order
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-11T13:02:34.825935+00:00
-- url     : https://prove2.me/submissions/bc160760-0893-46cc-b219-b04e2a247754

import Mathlib

set_option autoImplicit false

namespace Family209

open WeierstrassCurve
open WeierstrassCurve.Affine.Point

noncomputable def curve (F : Type*) [Field F] : WeierstrassCurve.Affine F :=
  ⟨0, 2, 0, 4, 3⟩

variable {F : Type*} [Field F]

private theorem nonsingular {x y : F}
    (he : y ^ 2 = x ^ 3 + 2 * x ^ 2 + 4 * x + 3)
    (h : 3 * x ^ 2 + 4 * x + 4 ≠ 0 ∨ y ≠ -y) : (curve F).Nonsingular x y := by
  refine (WeierstrassCurve.Affine.nonsingular_iff x y).mpr ⟨?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    simpa [curve] using he
  · norm_num [curve, ne_comm] at h ⊢
    exact h

private theorem doubling [DecidableEq F] {x y xx yy l : F}
    {hp : (curve F).Nonsingular x y} {hq : (curve F).Nonsingular xx yy}
    (hy : y ≠ -y)
    (hl : 3 * x ^ 2 + 4 * x + 4 = l * (y - -y))
    (hx : l ^ 2 - 2 - x - x = xx) (hy' : -(l * (xx - x) + y) = yy) :
    (some x y hp : (curve F).Point) + some x y hp = some xx yy hq := by
  have hy0 : y ≠ (curve F).negY x y := by simpa [curve, WeierstrassCurve.Affine.negY] using hy
  have hs : (curve F).slope x x y y = l := by
    simp only [WeierstrassCurve.Affine.slope, if_neg hy0]
    convert
      (div_eq_of_eq_mul (sub_ne_zero.mpr hy) hl) using 1
    simp [curve, WeierstrassCurve.Affine.negY]
    ring
  rw [add_self_of_Y_ne hy0]
  simp only [some.injEq, hs]
  constructor
  · simpa [curve, WeierstrassCurve.Affine.addX] using hx
  · simpa [curve, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, hx] using hy'

private theorem secant [DecidableEq F] {x y u v xx yy l : F}
    {hp : (curve F).Nonsingular x y} {hq : (curve F).Nonsingular u v}
    {hr : (curve F).Nonsingular xx yy}
    (hu : x ≠ u) (hl : y - v = l * (x - u))
    (hx : l ^ 2 - 2 - x - u = xx) (hy' : -(l * (xx - x) + y) = yy) :
    (some x y hp : (curve F).Point) + some u v hq = some xx yy hr := by
  have hs : (curve F).slope x u y v = l := by
    rw [WeierstrassCurve.Affine.slope, if_neg hu]
    exact div_eq_of_eq_mul (sub_ne_zero.mpr hu) hl
  rw [add_of_X_ne hu]
  simp only [some.injEq, hs]
  constructor
  · simpa [curve, WeierstrassCurve.Affine.addX] using hx
  · simpa [curve, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, hx] using hy'

private theorem not_zero_of_mul_eq_one {x t : F} (h : x * t = 1) : x ≠ 0 := by
  intro hz
  rw [hz, zero_mul] at h
  exact zero_ne_one h


variable [CharP F 5] [DecidableEq F] {a : F}
omit [DecidableEq F] in
private theorem on1 (ha : a^4 = a^2+a+3) :
    (curve F).Nonsingular (-a ^ 3 + 2 * a ^ 2 + a + 2) (-a ^ 3 + 2 * a ^ 2 + 2) := by
  have h5 : (5 : F) = 0 := CharP.cast_eq_zero F 5
  apply nonsingular
  · linear_combination (a ^ 5 - 6 * a ^ 4 + 10 * a ^ 3 - 8 * a ^ 2 + 26 * a - 34) * ha + (7 * a ^ 3 - 16 * a ^ 2 + 4 * a - 25) * h5
  · right
    intro hy
    have hn : (-a ^ 3 + 2 * a ^ 2 + 2) - (-(-a ^ 3 + 2 * a ^ 2 + 2)) ≠ 0 := by
      refine not_zero_of_mul_eq_one (t := (a ^ 3 - a ^ 2 - a + 2)) ?_
      linear_combination (-2 * a ^ 2 + 6 * a - 4) * ha + (2 * a - 1) * h5
    exact hn (sub_eq_zero.mpr hy)

private noncomputable def q1 (ha : a^4 = a^2+a+3) : (curve F).Point :=
  some (-a ^ 3 + 2 * a ^ 2 + a + 2) (-a ^ 3 + 2 * a ^ 2 + 2) (on1 ha)

omit [DecidableEq F] in
private theorem on2 (ha : a^4 = a^2+a+3) :
    (curve F).Nonsingular (-2 * a ^ 2 + 2 * a) (-2 * a ^ 3 + 2 * a ^ 2 + a - 2) := by
  have h5 : (5 : F) = 0 := CharP.cast_eq_zero F 5
  apply nonsingular
  · linear_combination (12 * a ^ 2 - 32 * a + 28) * ha + (5 * a ^ 2 - 16 * a + 17) * h5
  · right
    intro hy
    have hn : (-2 * a ^ 3 + 2 * a ^ 2 + a - 2) - (-(-2 * a ^ 3 + 2 * a ^ 2 + a - 2)) ≠ 0 := by
      refine not_zero_of_mul_eq_one (t := (-a ^ 3 + 2 * a ^ 2 - a - 1)) ?_
      linear_combination (4 * a ^ 2 - 12 * a + 14) * ha + (9 - 4 * a) * h5
    exact hn (sub_eq_zero.mpr hy)

private noncomputable def q2 (ha : a^4 = a^2+a+3) : (curve F).Point :=
  some (-2 * a ^ 2 + 2 * a) (-2 * a ^ 3 + 2 * a ^ 2 + a - 2) (on2 ha)

private theorem sum2 (ha : a^4 = a^2+a+3) :
    q1 ha + q1 ha = q2 ha := by
  have h5 : (5 : F) = 0 := CharP.cast_eq_zero F 5
  simp only [q1, q2]
  apply doubling (l := (a ^ 3 + 2 * a + 1))
  · intro h
    have hn : (-a ^ 3 + 2 * a ^ 2 + 2) - (-(-a ^ 3 + 2 * a ^ 2 + 2)) ≠ 0 := by
      refine not_zero_of_mul_eq_one (t := (a ^ 3 - a ^ 2 - a + 2)) ?_
      linear_combination (-2 * a ^ 2 + 6 * a - 4) * ha + (2 * a - 1) * h5
    exact hn (sub_eq_zero.mpr h)
  · linear_combination (5 * a ^ 2 - 16 * a + 15) * ha + (-5 * a ^ 3 + 9 * a ^ 2 - 5 * a + 13) * h5
  · linear_combination (a ^ 2 + 5) * ha + (a ^ 3 + 2 * a ^ 2 + a + 2) * h5
  · linear_combination (-a ^ 2 + 4 * a - 4) * ha + (3 * a ^ 3 - a ^ 2 + 2 * a - 2) * h5

omit [DecidableEq F] in
private theorem on4 (ha : a^4 = a^2+a+3) :
    (curve F).Nonsingular (-2 * a ^ 3 - 2 * a ^ 2 - 2 * a + 1) (2 * a ^ 3 - a ^ 2 + 2 * a - 1) := by
  have h5 : (5 : F) = 0 := CharP.cast_eq_zero F 5
  apply nonsingular
  · linear_combination (8 * a ^ 5 + 24 * a ^ 4 + 56 * a ^ 3 + 72 * a ^ 2 + 108 * a + 173) * ha + (66 * a ^ 3 + 101 * a ^ 2 + 103 * a + 102) * h5
  · right
    intro hy
    have hn : (2 * a ^ 3 - a ^ 2 + 2 * a - 1) - (-(2 * a ^ 3 - a ^ 2 + 2 * a - 1)) ≠ 0 := by
      refine not_zero_of_mul_eq_one (t := (a ^ 3 + a ^ 2 - a)) ?_
      linear_combination (4 * a ^ 2 + 2 * a + 2) * ha + (2 * a ^ 3 + 2 * a ^ 2 + 2 * a + 1) * h5
    exact hn (sub_eq_zero.mpr hy)

private noncomputable def q4 (ha : a^4 = a^2+a+3) : (curve F).Point :=
  some (-2 * a ^ 3 - 2 * a ^ 2 - 2 * a + 1) (2 * a ^ 3 - a ^ 2 + 2 * a - 1) (on4 ha)

private theorem sum4 (ha : a^4 = a^2+a+3) :
    q2 ha + q2 ha = q4 ha := by
  have h5 : (5 : F) = 0 := CharP.cast_eq_zero F 5
  simp only [q2, q4]
  apply doubling (l := (-2 * a ^ 3 + 2 * a ^ 2 - 2 * a))
  · intro h
    have hn : (-2 * a ^ 3 + 2 * a ^ 2 + a - 2) - (-(-2 * a ^ 3 + 2 * a ^ 2 + a - 2)) ≠ 0 := by
      refine not_zero_of_mul_eq_one (t := (-a ^ 3 + 2 * a ^ 2 - a - 1)) ?_
      linear_combination (4 * a ^ 2 - 12 * a + 14) * ha + (9 - 4 * a) * h5
    exact hn (sub_eq_zero.mpr h)
  · linear_combination (-8 * a ^ 2 + 16 * a - 8) * ha + (-4 * a ^ 3 + 8 * a - 4) * h5
  · linear_combination (4 * a ^ 2 - 8 * a + 16) * ha + (-2 * a ^ 3 + 6 * a ^ 2 - 2 * a + 9) * h5
  · linear_combination (-4 * a ^ 2 + 4 * a - 16) * ha + (2 * a ^ 3 - 7 * a ^ 2 - a - 9) * h5

omit [DecidableEq F] in
private theorem on8 (ha : a^4 = a^2+a+3) :
    (curve F).Nonsingular (-a ^ 3 - a ^ 2 - a + 1) (-2 * a ^ 3 + a ^ 2 - 2 * a + 1) := by
  have h5 : (5 : F) = 0 := CharP.cast_eq_zero F 5
  apply nonsingular
  · linear_combination (a ^ 5 + 3 * a ^ 4 + 7 * a ^ 3 + 10 * a ^ 2 + 5 * a + 23) * ha + (6 * a ^ 3 + 14 * a ^ 2 + 9 * a + 12) * h5
  · right
    intro hy
    have hn : (-2 * a ^ 3 + a ^ 2 - 2 * a + 1) - (-(-2 * a ^ 3 + a ^ 2 - 2 * a + 1)) ≠ 0 := by
      refine not_zero_of_mul_eq_one (t := (-a ^ 3 - a ^ 2 + a)) ?_
      linear_combination (4 * a ^ 2 + 2 * a + 2) * ha + (2 * a ^ 3 + 2 * a ^ 2 + 2 * a + 1) * h5
    exact hn (sub_eq_zero.mpr hy)

private noncomputable def q8 (ha : a^4 = a^2+a+3) : (curve F).Point :=
  some (-a ^ 3 - a ^ 2 - a + 1) (-2 * a ^ 3 + a ^ 2 - 2 * a + 1) (on8 ha)

private theorem sum8 (ha : a^4 = a^2+a+3) :
    q4 ha + q4 ha = q8 ha := by
  have h5 : (5 : F) = 0 := CharP.cast_eq_zero F 5
  simp only [q4, q8]
  apply doubling (l := 0)
  · intro h
    have hn : (2 * a ^ 3 - a ^ 2 + 2 * a - 1) - (-(2 * a ^ 3 - a ^ 2 + 2 * a - 1)) ≠ 0 := by
      refine not_zero_of_mul_eq_one (t := (a ^ 3 + a ^ 2 - a)) ?_
      linear_combination (4 * a ^ 2 + 2 * a + 2) * ha + (2 * a ^ 3 + 2 * a ^ 2 + 2 * a + 1) * h5
    exact hn (sub_eq_zero.mpr h)
  · linear_combination (12 * a ^ 2 + 24 * a + 48) * ha + (8 * a ^ 3 + 20 * a ^ 2 + 20 * a + 31) * h5
  · linear_combination (a ^ 3 + a ^ 2 + a - 1) * h5
  · ring

omit [DecidableEq F] in
private theorem on16 (ha : a^4 = a^2+a+3) :
    (curve F).Nonsingular (a ^ 3 + a ^ 2 + a + 1) (-a ^ 3 - 2 * a ^ 2 - a - 2) := by
  have h5 : (5 : F) = 0 := CharP.cast_eq_zero F 5
  apply nonsingular
  · linear_combination (-a ^ 5 - 3 * a ^ 4 - 7 * a ^ 3 - 15 * a ^ 2 - 25 * a - 43) * ha + (-15 * a ^ 3 - 24 * a ^ 2 - 25 * a - 27) * h5
  · right
    intro hy
    have hn : (-a ^ 3 - 2 * a ^ 2 - a - 2) - (-(-a ^ 3 - 2 * a ^ 2 - a - 2)) ≠ 0 := by
      refine not_zero_of_mul_eq_one (t := (-2 * a ^ 3 - 2 * a ^ 2 + 2 * a)) ?_
      linear_combination (4 * a ^ 2 + 12 * a + 12) * ha + (4 * a ^ 3 + 8 * a ^ 2 + 8 * a + 7) * h5
    exact hn (sub_eq_zero.mpr hy)

private noncomputable def q16 (ha : a^4 = a^2+a+3) : (curve F).Point :=
  some (a ^ 3 + a ^ 2 + a + 1) (-a ^ 3 - 2 * a ^ 2 - a - 2) (on16 ha)

private theorem sum16 (ha : a^4 = a^2+a+3) :
    q8 ha + q8 ha = q16 ha := by
  have h5 : (5 : F) = 0 := CharP.cast_eq_zero F 5
  simp only [q8, q16]
  apply doubling (l := (-2 * a ^ 3 - 2 * a ^ 2 + 2 * a))
  · intro h
    have hn : (-2 * a ^ 3 + a ^ 2 - 2 * a + 1) - (-(-2 * a ^ 3 + a ^ 2 - 2 * a + 1)) ≠ 0 := by
      refine not_zero_of_mul_eq_one (t := (-a ^ 3 - a ^ 2 + a)) ?_
      linear_combination (4 * a ^ 2 + 2 * a + 2) * ha + (2 * a ^ 3 + 2 * a ^ 2 + 2 * a + 1) * h5
    exact hn (sub_eq_zero.mpr h)
  · linear_combination (-5 * a ^ 2 + 2 * a + 8) * ha + (7 - 3 * a ^ 3) * h5
  · linear_combination (4 * a ^ 2 + 8 * a) * ha + (a ^ 3 + 5 * a ^ 2 + 5 * a - 1) * h5
  · linear_combination (4 * a ^ 2 + 8 * a + 8) * ha + (3 * a ^ 3 + 5 * a ^ 2 + 7 * a + 5) * h5

omit [DecidableEq F] in
private theorem on20 (_ha : a^4 = a^2+a+3) :
    (curve F).Nonsingular 1 0 := by
  have h5 : (5 : F) = 0 := CharP.cast_eq_zero F 5
  apply nonsingular
  · linear_combination (-2) * h5
  · left
    refine not_zero_of_mul_eq_one (t := 1) ?_
    linear_combination 2 * h5

private noncomputable def q20 (ha : a^4 = a^2+a+3) : (curve F).Point :=
  some 1 0 (on20 ha)

private theorem sum20 (ha : a^4 = a^2+a+3) :
    q16 ha + q4 ha = q20 ha := by
  have h5 : (5 : F) = 0 := CharP.cast_eq_zero F 5
  simp only [q4, q16, q20]
  apply secant (l := (-2 * a ^ 3 - 2 * a ^ 2 + 2 * a))
  · intro h
    have hn : (a ^ 3 + a ^ 2 + a + 1) - (-2 * a ^ 3 - 2 * a ^ 2 - 2 * a + 1) ≠ 0 := by
      refine not_zero_of_mul_eq_one (t := (a ^ 3 + a ^ 2 + a)) ?_
      linear_combination (3 * a ^ 2 + 6 * a + 12) * ha + (3 * a ^ 3 + 6 * a ^ 2 + 6 * a + 7) * h5
    exact hn (sub_eq_zero.mpr h)
  · linear_combination (6 * a ^ 2 + 12 * a + 12) * ha + (3 * a ^ 3 + 7 * a ^ 2 + 9 * a + 7) * h5
  · linear_combination (4 * a ^ 2 + 8 * a) * ha + (a ^ 3 + 5 * a ^ 2 + 5 * a - 1) * h5
  · linear_combination (-2 * a ^ 2 - 4 * a - 4) * ha + (-a ^ 3 - 2 * a ^ 2 - 3 * a - 2) * h5


private theorem q1_order (ha : a ^ 4 = a ^ 2 + a + 3) :
    addOrderOf (q1 ha) = 40 := by
  have h2 : (2 : ℕ) • q1 ha = q2 ha := by rw [two_nsmul, sum2]
  have h4 : (4 : ℕ) • q1 ha = q4 ha := by
    change (2 * 2 : ℕ) • q1 ha = q4 ha
    rw [mul_nsmul, h2, two_nsmul, sum4]
  have h8 : (8 : ℕ) • q1 ha = q8 ha := by
    change (4 * 2 : ℕ) • q1 ha = q8 ha
    rw [mul_nsmul, h4, two_nsmul, sum8]
  have h16 : (16 : ℕ) • q1 ha = q16 ha := by
    change (8 * 2 : ℕ) • q1 ha = q16 ha
    rw [mul_nsmul, h8, two_nsmul, sum16]
  have h20 : (20 : ℕ) • q1 ha = q20 ha := by
    change (16 + 4 : ℕ) • q1 ha = q20 ha
    rw [add_nsmul, h16, h4, sum20]
  have h40 : (40 : ℕ) • q1 ha = 0 := by
    change (20 * 2 : ℕ) • q1 ha = 0
    rw [mul_nsmul, h20, two_nsmul]
    exact add_self_of_Y_eq (by simp [curve, WeierstrassCurve.Affine.negY])
  refine addOrderOf_eq_of_nsmul_and_div_prime_nsmul (by decide) h40 ?_
  intro p hp hd
  have hd' : p ∣ 2 ^ 3 * 5 := hd
  rcases hp.dvd_mul.mp hd' with htwo | hfive
  · obtain rfl := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow htwo)
    rw [show 40 / 2 = 20 by decide, h20]
    exact some_ne_zero _
  · obtain rfl := (Nat.prime_five.dvd_iff_eq hp.ne_one).mp hfive
    rw [show 40 / 5 = 8 by decide, h8]
    exact some_ne_zero _

/-- The paper's normalized affine map on the four points of the orbit. -/
def orbitImage (a b r : F) : F × F := (r * a / r, b ^ 2 / r ^ 2)

/-- Coordinates on the Weierstrass model from the branch point `(a^78, 0)`. -/
def sourceX (a : F) : F := 4 * (a ^ 78) ^ 3 / (a - a ^ 78)
def sourceY (a : F) : F := 4 * (a ^ 78) ^ 3 * (2 - a) / (a - a ^ 78) ^ 2

omit [DecidableEq F] in
private theorem sigma_coordinate (ha : a^4 = a^2+a+3) :
    a ^ 78 = (-a ^ 3 - a ^ 2 - a) := by
  have h5 : (5 : F) = 0 := CharP.cast_eq_zero F 5
  have p4 : a ^ 4 = (a ^ 2 + a - 2) := by
    linear_combination 1 * ha + 1 * h5
  have p8 : a ^ 8 = (2 * a ^ 3 - 2 * a ^ 2 + 2 * a + 2) := by
    rw [show a ^ 8 = (a ^ 4) ^ 2 by ring, p4]
    linear_combination 1 * ha + (1 - a) * h5
  have p16 : a ^ 16 = (a ^ 3 + a ^ 2 + 2) := by
    rw [show a ^ 16 = (a ^ 8) ^ 2 by ring, p8]
    linear_combination (4 * a ^ 2 - 8 * a + 16) * ha + (-a ^ 3 + 3 * a ^ 2 + 10) * h5
  have p32 : a ^ 32 = (2 * a ^ 3 + a ^ 2 - 2 * a) := by
    rw [show a ^ 32 = (a ^ 16) ^ 2 by ring, p16]
    linear_combination (a ^ 2 + 2 * a + 2) * ha + (a ^ 3 + 2 * a ^ 2 + 2 * a + 2) * h5
  have p64 : a ^ 64 = (-a ^ 3 + 2 * a ^ 2 - a + 1) := by
    rw [show a ^ 64 = (a ^ 32) ^ 2 by ring, p32]
    linear_combination (4 * a ^ 2 + 4 * a - 3) * ha + (a ^ 3 + 3 * a ^ 2 + 2 * a - 2) * h5
  rw [show a ^ 78 = a ^ 64 * a ^ 8 * a ^ 4 * a ^ 2 by ring, p64, p8, p4]
  linear_combination (-2 * a ^ 6 + 4 * a ^ 5 - 12 * a ^ 3 + 20 * a ^ 2 - 12 * a + 10) * ha + (-5 * a ^ 3 + 11 * a ^ 2 - 5 * a + 6) * h5

omit [DecidableEq F] in
private theorem source_coordinates (ha : a^4 = a^2+a+3) :
    sourceX a = (-a ^ 3 + 2 * a ^ 2 + a + 2) ∧ sourceY a = (-a ^ 3 + 2 * a ^ 2 + 2) := by
  have h5 : (5 : F) = 0 := CharP.cast_eq_zero F 5
  have hden : a - (-a ^ 3 - a ^ 2 - a) ≠ 0 := by
    refine not_zero_of_mul_eq_one (t := (-2 * a ^ 2 - a + 2)) ?_
    linear_combination (-2 * a - 3) * ha + (-a ^ 3 - a ^ 2 - a - 2) * h5
  simp only [sourceX, sourceY, sigma_coordinate ha]
  constructor
  · apply (div_eq_iff hden).2
    linear_combination (-4 * a ^ 5 - 12 * a ^ 4 - 28 * a ^ 3 - 43 * a ^ 2 - 77 * a - 120) * ha + (-43 * a ^ 3 - 66 * a ^ 2 - 71 * a - 72) * h5
  · apply (div_eq_iff (pow_ne_zero 2 hden)).2
    linear_combination (4 * a ^ 6 + 5 * a ^ 5 + 4 * a ^ 4 - 10 * a ^ 3 - 19 * a ^ 2 - 35 * a - 55) * ha + (-20 * a ^ 3 - 31 * a ^ 2 - 32 * a - 33) * h5

omit [DecidableEq F] in
private theorem orbit_coordinates {b : F} (ha : a ^ 4 = a ^ 2 + a + 3)
    (hb : b ^ 2 = 2 - a) :
    (a ^ 4 + 1 = b ^ 4) ∧ b ≠ 0 ∧
    orbitImage a b 1 = (a, 2 - a) ∧
    orbitImage a b 2 = (a, -(2 - a)) ∧
    orbitImage a b 3 = (a, -(2 - a)) ∧
    orbitImage a b 4 = (a, 2 - a) := by
  have h5 : (5 : F) = 0 := CharP.cast_eq_zero F 5
  have h2 : (2 : F) ≠ 0 := fun h => by
    have hd := (CharP.cast_eq_zero_iff F 5 2).mp h
    exact (by decide : ¬ 5 ∣ 2) hd
  have h3 : (3 : F) ≠ 0 := fun h => by
    have hd := (CharP.cast_eq_zero_iff F 5 3).mp h
    exact (by decide : ¬ 5 ∣ 3) hd
  have h4 : (4 : F) ≠ 0 := fun h => by
    have hd := (CharP.cast_eq_zero_iff F 5 4).mp h
    exact (by decide : ¬ 5 ∣ 4) hd
  have h_b_ne : b ≠ 0 := by
    intro bz
    have hz : 2 - a = 0 := by simpa [bz] using hb.symm
    have he : a = 2 := (sub_eq_zero.mp hz).symm
    rw [he] at ha
    have ho : (1 : F) = 0 := by linear_combination 3 * ha - 4 * h5
    exact one_ne_zero ho
  refine ⟨?_, h_b_ne, ?_, ?_, ?_, ?_⟩
  · calc
      a ^ 4 + 1 = (2 - a) ^ 2 := by linear_combination ha + a * h5
      _ = b ^ 4 := by rw [← hb]; ring
  · simp [orbitImage, hb]
  · apply Prod.ext
    · exact (div_eq_iff h2).2 (mul_comm _ _)
    · apply (div_eq_iff (pow_ne_zero 2 h2)).2
      rw [hb]
      linear_combination (2 - a) * h5
  · apply Prod.ext
    · exact (div_eq_iff h3).2 (mul_comm _ _)
    · apply (div_eq_iff (pow_ne_zero 2 h3)).2
      rw [hb]
      linear_combination 2 * (2 - a) * h5
  · apply Prod.ext
    · exact (div_eq_iff h4).2 (mul_comm _ _)
    · apply (div_eq_iff (pow_ne_zero 2 h4)).2
      rw [hb]
      linear_combination (-3) * (2 - a) * h5

/-- The explicit Family 209 lift and its order-40 point, using Mathlib's group law. -/
theorem explicit_orbit {b : F} (ha : a ^ 4 = a ^ 2 + a + 3) (hb : b ^ 2 = 2 - a) :
    (a ^ 4 + 1 = b ^ 4) ∧ b ≠ 0 ∧
    orbitImage a b 1 = (a, 2 - a) ∧
    orbitImage a b 2 = (a, -(2 - a)) ∧
    orbitImage a b 3 = (a, -(2 - a)) ∧
    orbitImage a b 4 = (a, 2 - a) ∧
    ∃ hq : (curve F).Nonsingular (sourceX a) (sourceY a),
      let Q : (curve F).Point := some _ _ hq
      addOrderOf Q = 40 ∧
      Q + (4 : ℕ) • (-Q) + (9 : ℕ) • (-Q) + (16 : ℕ) • Q = (4 : ℕ) • Q ∧
      ((∀ R : (curve F).Point, (391680 : ℕ) • R = 0) →
        (¬ ∃ R : (curve F).Point, (5 : ℕ) • R = Q) ∧
        (¬ ∃ R : (curve F).Point, (5 : ℕ) • R = (4 : ℕ) • Q)) := by
  rcases orbit_coordinates ha hb with ⟨hF, hb0, h1, h2, h3, h4⟩
  refine ⟨hF, hb0, h1, h2, h3, h4, ?_⟩
  obtain ⟨hx, hy⟩ := source_coordinates ha
  have hq : (curve F).Nonsingular (sourceX a) (sourceY a) := by
    rw [hx, hy]
    exact on1 ha
  refine ⟨hq, ?_⟩
  let Q : (curve F).Point := some _ _ hq
  have hQ : Q = q1 ha := by
    simp only [Q, q1, hx, hy]
  have horder : addOrderOf Q = 40 := by rw [hQ, q1_order]
  refine ⟨horder, ?_, ?_⟩
  · change Q + (4 : ℕ) • (-Q) + (9 : ℕ) • (-Q) + (16 : ℕ) • Q = (4 : ℕ) • Q
    abel
  · intro annihilates
    constructor
    · rintro ⟨R, hR⟩
      change (5 : ℕ) • R = Q at hR
      have h : (78336 : ℕ) • Q = 0 := by rw [← hR, ← mul_nsmul]; exact annihilates R
      have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
      rw [horder] at hd
      exact (by decide : ¬ 40 ∣ 78336) hd
    · rintro ⟨R, hR⟩
      change (5 : ℕ) • R = (4 : ℕ) • Q at hR
      have h : (78336 : ℕ) • ((4 : ℕ) • Q) = 0 := by
        rw [← hR, ← mul_nsmul]
        exact annihilates R
      rw [← mul_nsmul] at h
      have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
      rw [horder] at hd
      exact (by decide : ¬ 40 ∣ 78336 * 4) hd

end Family209

theorem solution {F : Type} [Field F] [CharP F 5] [DecidableEq F]
    (a b : F) (ha : a ^ 4 = a ^ 2 + a + 3) (hb : b ^ 2 = 2 - a) :
    let W : WeierstrassCurve.Affine F := ⟨0, 2, 0, 4, 3⟩
    let sigma := a ^ 78
    let x := 4 * sigma ^ 3 / (a - sigma)
    let y := 4 * sigma ^ 3 * (2 - a) / (a - sigma) ^ 2
    let image (r : F) : F × F := (r * a / r, b ^ 2 / r ^ 2)
    (a ^ 4 + 1 = b ^ 4) ∧ b ≠ 0 ∧
    image 1 = (a, 2 - a) ∧ image 2 = (a, -(2 - a)) ∧
    image 3 = (a, -(2 - a)) ∧ image 4 = (a, 2 - a) ∧
    ∃ hq : W.Nonsingular x y,
      let Q : W.Point := WeierstrassCurve.Affine.Point.some _ _ hq
      addOrderOf Q = 40 ∧
      Q + (4 : ℕ) • (-Q) + (9 : ℕ) • (-Q) + (16 : ℕ) • Q = (4 : ℕ) • Q ∧
      ((∀ R : W.Point, (391680 : ℕ) • R = 0) →
        (¬ ∃ R : W.Point, (5 : ℕ) • R = Q) ∧
        (¬ ∃ R : W.Point, (5 : ℕ) • R = (4 : ℕ) • Q)) :=
  Family209.explicit_orbit ha hb
