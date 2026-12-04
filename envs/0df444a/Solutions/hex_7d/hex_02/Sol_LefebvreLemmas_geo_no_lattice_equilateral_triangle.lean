-- Prove2me | solution 1 for LefebvreLemmas.geo_no_lattice_equilateral_triangle
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:51:10.507752+00:00
-- url     : https://prove2.me/submissions/ecacb7b1-dae6-4d06-a905-b508871a9c07

import Mathlib

set_option autoImplicit false
theorem solution (a b c : ℤ × ℤ) (hab : a ≠ b)
    (h1 : (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 = (b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2)
    (h2 : (b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2 = (c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) : False := by
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by'⟩
  rcases c with ⟨cx, cy⟩
  let x := ax - bx
  let y := ay - by'
  let u := cx - bx
  let v := cy - by'
  let D := x^2 + y^2
  let T := 2*(x*v-y*u)
  have he : D = u^2 + v^2 := by
    dsimp [D,x,y,u,v]
    dsimp at h1
    linear_combination h1
  have hd : 2*(x*u+y*v) = D := by
    dsimp [D,x,y,u,v]
    dsimp at h2
    linear_combination h2
  have hid : T^2 = 3*D^2 := by
    have h : T^2 + (2*(x*u+y*v))^2 = 4*D*(u^2+v^2) := by dsimp [T,D]; ring
    rw [hd, ← he] at h
    nlinarith only [h]
  have hn : D ≠ 0 := by
    intro h
    change x^2 + y^2 = 0 at h
    have hx : x = 0 := by apply sq_eq_zero_iff.mp; nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by apply sq_eq_zero_iff.mp; nlinarith [sq_nonneg x, sq_nonneg y]
    exact hab (Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy))
  have hq : (T : ℚ)^2 = 3*(D : ℚ)^2 := by exact_mod_cast hid
  have hnq : (D : ℚ) ≠ 0 := by exact_mod_cast hn
  have hsq : IsSquare ((3 : ℕ) : ℚ) := by
    refine ⟨(T : ℚ) / D, ?_⟩
    change (3 : ℚ) = ((T : ℚ) / D) * ((T : ℚ) / D)
    rw [← sq, div_pow]
    exact (eq_div_iff (pow_ne_zero 2 hnq)).mpr hq.symm
  exact Nat.prime_three.not_isSquare (Rat.isSquare_natCast_iff.mp hsq)
