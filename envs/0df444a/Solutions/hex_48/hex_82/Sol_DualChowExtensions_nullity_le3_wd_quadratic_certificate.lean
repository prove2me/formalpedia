-- Prove2me | solution 1 for DualChowExtensions.nullity_le3_wd_quadratic_certificate
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:17:15.397773+00:00
-- url     : https://prove2.me/submissions/bf50df3f-1fea-4101-b707-1f7d6ff15bb6

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP
import Theorems.hex_5b.hex_62.Thm_DualChowExtensions_quad_expand_4
import Theorems.hex_6a.hex_02.Thm_DualChowExtensions_sq_binom_int
import Theorems.hex_8a.hex_60.Thm_DualChowExtensions_sq_nonneg_int

open DualChowExtensions

theorem solution (u x0 x1 x2 x3 : Int)
    (hu : 1 ≤ u) (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) :
    let a0 : Int := 24
    let a1 : Int := 24 * u
    let a2 : Int := 12 * u * (u + 1)
    let a3 : Int := 4 * u * (u + 1) * (u + 2)
    let s1 : Int := 24
    let s2 : Int := 24 * (u + 1)
    let s3 : Int := 12 * (u + 1) * (u + 2)
    let t0 : Int := 24 * (u - 1)
    let t1 : Int := 12 * u * (u - 1)
    let t2 : Int := 4 * (u + 1) * u * (u - 1)
    let t3 : Int := (u + 2) * (u + 1) * u * (u - 1)
    let Ψjp := a0 * x0 + a1 * x1 + a2 * x2 + a3 * x3
    let dΨ  := s1 * x1 + s2 * x2 + s3 * x3
    let Tu  := t0 * x0 + t1 * x1 + t2 * x2 + t3 * x3
    dΨ * Tu ≤ Ψjp * Ψjp := by
  intro a0 a1 a2 a3 s1 s2 s3 t0 t1 t2 t3 Ψjp dΨ Tu
  have hexp := quad_expand_4 a0 a1 a2 a3 s1 s2 s3 t0 t1 t2 t3 x0 x1 x2 x3
  have hu1 : 0 ≤ u + 1 := by omega
  have hu2 : 0 ≤ u + 2 := by omega
  have hu3 : 0 ≤ u + 3 := by omega
  have hu7 : 0 ≤ u + 7 := by omega
  have hum1 : 0 ≤ u - 1 := by omega
  have hu0 : 0 ≤ u := by omega
  -- Helper: pull a constant out of a product cleanly
  have cmul : ∀ (k m x y : Int), (k * x) * (m * y) = (k * m) * (x * y) := by
    intro k m x y; rw [Int.mul_assoc, Int.mul_left_comm x m y, ← Int.mul_assoc]
  have cmulL : ∀ (k m x : Int), k * (m * x) = (k * m) * x := fun k m x => (Int.mul_assoc k m x).symm
  let u1 : Int := u + 1
  let u2 : Int := u + 2
  let um1 : Int := u - 1
  -- Rewrite each of the 10 coefficients cleanly with u1, u2, um1 opaque during reassociation:
  have hc00 : a0 * a0 = 576 := by decide
  have hc01 : 2 * a0 * a1 - s1 * t0 = 576 * u1 := by
    dsimp only [a0, a1, s1, t0, u1]; simp only [Int.mul_sub, Int.mul_add]; omega
  have hc02 : 2 * a0 * a2 - s2 * t0 = 576 * u1 := by
    have h1 : 2 * a0 * a2 = 576 * (u * u1) := by
      change (2 * 24) * ((12 * u) * u1) = 576 * (u * u1)
      rw [show (2 : Int) * 24 = 48 from rfl, Int.mul_assoc 12 u u1, cmulL 48 12 (u * u1)]
      rfl
    have h2 : s2 * t0 = 576 * (u1 * um1) := by
      change (24 * u1) * (24 * um1) = 576 * (u1 * um1)
      rw [cmul 24 24 u1 um1]; rfl
    rw [h1, h2, ← Int.mul_sub]
    have h3 : u * u1 - u1 * um1 = u1 := by
      rw [Int.mul_comm u u1, ← Int.mul_sub]; dsimp only [um1]; simp only [Int.mul_sub]; omega
    rw [h3]
  let c3 : Int := 2 * (3 - u) * u1 * u2
  have hc03 : 2 * a0 * a3 - s3 * t0 = 2 * 24 * c3 := by
    have h1 : 2 * a0 * a3 = (192 * u) * (u1 * u2) := by
      change (2 * 24) * (((4 * u) * u1) * u2) = (192 * u) * (u1 * u2)
      rw [show (2 : Int) * 24 = 48 from rfl, Int.mul_assoc (4 * u) u1 u2,
          ← Int.mul_assoc 48 (4 * u) (u1 * u2), ← Int.mul_assoc 48 4 u]
      rfl
    have h2 : s3 * t0 = (288 * um1) * (u1 * u2) := by
      change ((12 * u1) * u2) * (24 * um1) = (288 * um1) * (u1 * u2)
      rw [Int.mul_assoc 12 u1 u2, cmul 12 24 (u1 * u2) um1, Int.mul_comm (u1 * u2) um1,
          ← Int.mul_assoc (12 * 24) um1 (u1 * u2)]
      rfl
    have h3 : 2 * 24 * c3 = (96 * (3 - u)) * (u1 * u2) := by
      change (2 * 24) * (((2 * (3 - u)) * u1) * u2) = (96 * (3 - u)) * (u1 * u2)
      rw [show (2 : Int) * 24 = 48 from rfl, Int.mul_assoc (2 * (3 - u)) u1 u2,
          ← Int.mul_assoc 48 (2 * (3 - u)) (u1 * u2), ← Int.mul_assoc 48 2 (3 - u)]
      rfl
    rw [h1, h2, h3, ← Int.sub_mul]
    congr 1; dsimp only [um1]; simp only [Int.mul_sub]; omega
  have hc11 : a1 * a1 - s1 * t1 = 288 * u * u1 := by
    have h1 : a1 * a1 = 576 * (u * u) := by
      change (24 * u) * (24 * u) = 576 * (u * u); rw [cmul 24 24 u u]; rfl
    have h2 : s1 * t1 = 288 * (u * um1) := by
      change 24 * ((12 * u) * um1) = 288 * (u * um1)
      rw [Int.mul_assoc 12 u um1, cmulL 24 12 (u * um1)]; rfl
    have h3 : 288 * u * u1 = 288 * (u * u1) := Int.mul_assoc _ _ _
    rw [h1, h2, h3]; dsimp only [u1, um1]; simp only [Int.mul_sub, Int.mul_add]; omega
  have hc12 : 2 * a1 * a2 - s1 * t2 - s2 * t1 = 192 * u * u1 * u2 := by
    have h1 : 2 * a1 * a2 = (576 * u) * (u * u1) := by
      change (2 * (24 * u)) * ((12 * u) * u1) = (576 * u) * (u * u1)
      rw [← Int.mul_assoc 2 24 u, show (2 : Int) * 24 = 48 from rfl,
          Int.mul_assoc 12 u u1, cmul 48 12 u (u * u1), ← Int.mul_assoc (48 * 12) u (u * u1)]
      rfl
    have h2 : s1 * t2 = (96 * um1) * (u * u1) := by
      change 24 * (((4 * u1) * u) * um1) = (96 * um1) * (u * u1)
      rw [Int.mul_assoc 4 u1 u, Int.mul_comm u1 u, Int.mul_assoc 4 (u * u1) um1,
          cmulL 24 4 ((u * u1) * um1), Int.mul_comm (u * u1) um1,
          ← Int.mul_assoc (24 * 4) um1 (u * u1)]
      rfl
    have h3 : s2 * t1 = (288 * um1) * (u * u1) := by
      change (24 * u1) * ((12 * u) * um1) = (288 * um1) * (u * u1)
      rw [Int.mul_assoc 12 u um1, cmul 24 12 u1 (u * um1),
          Int.mul_left_comm u1 u um1, Int.mul_comm u1 um1,
          ← Int.mul_assoc u um1 u1, Int.mul_comm u um1,
          Int.mul_assoc um1 u u1, ← Int.mul_assoc (24 * 12) um1 (u * u1)]
      rfl
    have h4 : 192 * u * u1 * u2 = (192 * u2) * (u * u1) := by
      rw [Int.mul_assoc 192 u u1, Int.mul_assoc 192 (u * u1) u2, Int.mul_comm (u * u1) u2,
          ← Int.mul_assoc 192 u2 (u * u1)]
    rw [h1, h2, h3, h4, ← Int.sub_mul, ← Int.sub_mul]
    congr 1; dsimp only [u2, um1]; simp only [Int.mul_sub, Int.mul_add]; omega
  have hc13 : 2 * a1 * a3 - s1 * t3 - s3 * t1 = 24 * u * u1 * u2 * (u + 7) := by
    let B := u * u1 * u2
    have h1 : 2 * a1 * a3 = (192 * u) * B := by
      change (2 * (24 * u)) * (((4 * u) * u1) * u2) = (192 * u) * (u * u1 * u2)
      rw [← Int.mul_assoc 2 24 u, show (2 : Int) * 24 = 48 from rfl,
          Int.mul_assoc 4 u u1, Int.mul_assoc 4 (u * u1) u2,
          cmul 48 4 u (u * u1 * u2), ← Int.mul_assoc (48 * 4) u (u * u1 * u2)]
      rfl
    have h2 : s1 * t3 = (24 * um1) * B := by
      change 24 * (((u2 * u1) * u) * um1) = (24 * um1) * (u * u1 * u2)
      have hord : (u2 * u1) * u = u * u1 * u2 := by
        rw [Int.mul_comm u2 u1, Int.mul_comm (u1 * u2) u, ← Int.mul_assoc]
      rw [hord, Int.mul_comm (u * u1 * u2) um1, ← Int.mul_assoc 24 um1 (u * u1 * u2)]
    have h3 : s3 * t1 = (144 * um1) * B := by
      change ((12 * u1) * u2) * ((12 * u) * um1) = (144 * um1) * (u * u1 * u2)
      rw [Int.mul_assoc 12 u1 u2, Int.mul_assoc 12 u um1,
          cmul 12 12 (u1 * u2) (u * um1),
          Int.mul_left_comm (u1 * u2) u um1, Int.mul_comm (u1 * u2) um1,
          ← Int.mul_assoc u um1 (u1 * u2), Int.mul_comm u um1,
          Int.mul_assoc um1 u (u1 * u2), ← Int.mul_assoc u u1 u2,
          ← Int.mul_assoc (12 * 12) um1 (u * u1 * u2)]
      rfl
    have h4 : 24 * u * u1 * u2 * (u + 7) = (24 * (u + 7)) * B := by
      dsimp only [B]
      rw [Int.mul_assoc 24 u u1, Int.mul_assoc 24 (u * u1) u2,
          Int.mul_assoc 24 (u * u1 * u2) (u + 7), Int.mul_comm (u * u1 * u2) (u + 7),
          ← Int.mul_assoc 24 (u + 7) (u * u1 * u2)]
    rw [h1, h2, h3, h4, ← Int.sub_mul, ← Int.sub_mul]
    congr 1; dsimp only [um1]; simp only [Int.mul_sub, Int.mul_add]; omega
  have hc22 : a2 * a2 - s2 * t2 = 48 * u * u1 * u1 * u2 := by
    let B := u * u1 * u1
    have h1 : a2 * a2 = (144 * u) * B := by
      change ((12 * u) * u1) * ((12 * u) * u1) = (144 * u) * (u * u1 * u1)
      rw [Int.mul_assoc 12 u u1, cmul 12 12 (u * u1) (u * u1),
          Int.mul_assoc u u1 (u * u1), Int.mul_left_comm u1 u u1,
          ← Int.mul_assoc u u (u1 * u1), Int.mul_assoc u u (u1 * u1),
          ← Int.mul_assoc (12 * 12) u (u * (u1 * u1)), ← Int.mul_assoc u u1 u1]
      rfl
    have h2 : s2 * t2 = (96 * um1) * B := by
      change (24 * u1) * (((4 * u1) * u) * um1) = (96 * um1) * (u * u1 * u1)
      rw [Int.mul_assoc 4 u1 u, Int.mul_assoc 4 (u1 * u) um1,
          cmul 24 4 u1 ((u1 * u) * um1), ← Int.mul_assoc u1 (u1 * u) um1,
          Int.mul_comm (u1 * (u1 * u)) um1, ← Int.mul_assoc (24 * 4) um1 (u1 * (u1 * u))]
      have hord : u1 * (u1 * u) = u * u1 * u1 := by
        rw [Int.mul_comm u1 u, ← Int.mul_assoc u1 u u1, Int.mul_comm u1 u]
      rw [hord]; rfl
    have h3 : 48 * u * u1 * u1 * u2 = (48 * u2) * B := by
      dsimp only [B]
      rw [Int.mul_assoc 48 u u1, Int.mul_assoc 48 (u * u1) u1,
          Int.mul_assoc 48 (u * u1 * u1) u2, Int.mul_comm (u * u1 * u1) u2,
          ← Int.mul_assoc 48 u2 (u * u1 * u1)]
    rw [h1, h2, h3, ← Int.sub_mul]
    congr 1; dsimp only [u2, um1]; simp only [Int.mul_sub, Int.mul_add]; omega
  have hc23 : 2 * a2 * a3 - s2 * t3 - s3 * t2 = 24 * u * u1 * u1 * u2 * (u + 3) := by
    let B := u * u1 * u1 * u2
    have h1 : 2 * a2 * a3 = (96 * u) * B := by
      change (2 * ((12 * u) * u1)) * (((4 * u) * u1) * u2) = (96 * u) * (u * u1 * u1 * u2)
      rw [Int.mul_assoc 12 u u1, ← Int.mul_assoc 2 12 (u * u1),
          Int.mul_assoc 4 u u1, Int.mul_assoc 4 (u * u1) u2,
          cmul (2 * 12) 4 (u * u1) (u * u1 * u2)]
      have hord : (u * u1) * (u * u1 * u2) = u * (u * u1 * u1 * u2) := by
        rw [← Int.mul_assoc (u * u1) (u * u1) u2,
            Int.mul_assoc u u1 (u * u1), Int.mul_left_comm u1 u u1,
            ← Int.mul_assoc u u (u1 * u1), Int.mul_assoc u u (u1 * u1),
            Int.mul_assoc u (u * (u1 * u1)) u2, ← Int.mul_assoc u u1 u1]
      rw [hord, ← Int.mul_assoc (2 * 12 * 4) u (u * u1 * u1 * u2)]; rfl
    have h2 : s2 * t3 = (24 * um1) * B := by
      change (24 * u1) * (((u2 * u1) * u) * um1) = (24 * um1) * (u * u1 * u1 * u2)
      have hord : (u2 * u1) * u = u * u1 * u2 := by
        rw [Int.mul_comm u2 u1, Int.mul_comm (u1 * u2) u, ← Int.mul_assoc]
      rw [hord, Int.mul_assoc 24 u1 ((u * u1 * u2) * um1),
          ← Int.mul_assoc u1 (u * u1 * u2) um1, Int.mul_comm (u1 * (u * u1 * u2)) um1,
          ← Int.mul_assoc 24 um1 (u1 * (u * u1 * u2))]
      congr 1
      rw [← Int.mul_assoc u1 (u * u1) u2, Int.mul_comm u1 (u * u1)]
    have h3 : s3 * t2 = (48 * um1) * B := by
      change ((12 * u1) * u2) * (((4 * u1) * u) * um1) = (48 * um1) * (u * u1 * u1 * u2)
      rw [Int.mul_assoc 12 u1 u2, Int.mul_assoc 4 u1 u, Int.mul_assoc 4 (u1 * u) um1,
          cmul 12 4 (u1 * u2) ((u1 * u) * um1),
          ← Int.mul_assoc (u1 * u2) (u1 * u) um1,
          Int.mul_comm ((u1 * u2) * (u1 * u)) um1,
          ← Int.mul_assoc (12 * 4) um1 ((u1 * u2) * (u1 * u))]
      have hord : (u1 * u2) * (u1 * u) = u * u1 * u1 * u2 := by
        rw [Int.mul_comm u1 u, Int.mul_comm (u1 * u2) (u * u1), ← Int.mul_assoc (u * u1) u1 u2]
      rw [hord]; rfl
    have h4 : 24 * u * u1 * u1 * u2 * (u + 3) = (24 * (u + 3)) * B := by
      dsimp only [B]
      rw [Int.mul_assoc 24 u u1, Int.mul_assoc 24 (u * u1) u1,
          Int.mul_assoc 24 (u * u1 * u1) u2, Int.mul_assoc 24 (u * u1 * u1 * u2) (u + 3),
          Int.mul_comm (u * u1 * u1 * u2) (u + 3), ← Int.mul_assoc 24 (u + 3) (u * u1 * u1 * u2)]
    rw [h1, h2, h3, h4, ← Int.sub_mul, ← Int.sub_mul]
    congr 1; dsimp only [um1]; simp only [Int.mul_sub, Int.mul_add]; omega
  have hc33 : a3 * a3 - s3 * t3
      = c3 * c3 + 36 * um1 * u1 * u1 * u2 * u2 := by
    let Q := (u1 * u2) * (u1 * u2)
    have h1 : a3 * a3 = (16 * (u * u)) * Q := by
      change (((4 * u) * u1) * u2) * (((4 * u) * u1) * u2) = (16 * (u * u)) * ((u1 * u2) * (u1 * u2))
      rw [Int.mul_assoc (4 * u) u1 u2, cmul (4 * u) (4 * u) (u1 * u2) (u1 * u2),
          cmul 4 4 u u]; rfl
    have h2 : s3 * t3 = (12 * (u * um1)) * Q := by
      change ((12 * u1) * u2) * (((u2 * u1) * u) * um1) = (12 * (u * um1)) * ((u1 * u2) * (u1 * u2))
      have hord : ((u2 * u1) * u) * um1 = (u1 * u2) * (u * um1) := by
        rw [Int.mul_comm u2 u1, Int.mul_assoc (u1 * u2) u um1]
      rw [hord, Int.mul_assoc 12 u1 u2, Int.mul_assoc 12 (u1 * u2) ((u1 * u2) * (u * um1)),
          ← Int.mul_assoc (u1 * u2) (u1 * u2) (u * um1),
          Int.mul_comm ((u1 * u2) * (u1 * u2)) (u * um1),
          ← Int.mul_assoc 12 (u * um1) ((u1 * u2) * (u1 * u2))]
    have h3 : c3 * c3 = (4 * ((3 - u) * (3 - u))) * Q := by
      change (((2 * (3 - u)) * u1) * u2) * (((2 * (3 - u)) * u1) * u2)
           = (4 * ((3 - u) * (3 - u))) * ((u1 * u2) * (u1 * u2))
      rw [Int.mul_assoc (2 * (3 - u)) u1 u2,
          cmul (2 * (3 - u)) (2 * (3 - u)) (u1 * u2) (u1 * u2),
          cmul 2 2 (3 - u) (3 - u)]; rfl
    have h4 : 36 * um1 * u1 * u1 * u2 * u2 = (36 * um1) * Q := by
      dsimp only [Q]
      have hQ : u1 * u1 * u2 * u2 = (u1 * u2) * (u1 * u2) := by
        rw [Int.mul_assoc (u1 * u1) u2 u2, Int.mul_assoc u1 u1 (u2 * u2),
            Int.mul_left_comm u1 u2 u2, ← Int.mul_assoc u1 u2 (u1 * u2)]
      rw [Int.mul_assoc (36 * um1) u1 u1, Int.mul_assoc (36 * um1) (u1 * u1) u2,
          Int.mul_assoc (36 * um1) (u1 * u1 * u2) u2, hQ]
    rw [h1, h2, h3, h4, ← Int.sub_mul, ← Int.add_mul]
    congr 1; dsimp only [um1]; simp only [Int.mul_sub, Int.sub_mul]; omega
  -- Complete the square cleanly via sq_binom_int (keeping c3 opaque!)
  have hsq : (24 * x0 + c3 * x3) * (24 * x0 + c3 * x3)
      = 576 * (x0 * x0) + (2 * 24 * c3) * (x0 * x3) + (c3 * c3) * (x3 * x3) := by
    have hs := sq_binom_int 24 c3 x0 x3
    rw [show (24 : Int) * 24 = 576 from rfl] at hs
    exact hs
  -- Nonnegativity of square and all 8 remaining terms!
  have nn_sq : 0 ≤ (24 * x0 + c3 * x3) * (24 * x0 + c3 * x3) := sq_nonneg_int _
  have nn_01 : 0 ≤ (576 * u1) * (x0 * x1) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hu1) (Int.mul_nonneg hx0 hx1)
  have nn_02 : 0 ≤ (576 * u1) * (x0 * x2) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hu1) (Int.mul_nonneg hx0 hx2)
  have nn_11 : 0 ≤ (288 * u * u1) * (x1 * x1) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hu0) hu1) (Int.mul_nonneg hx1 hx1)
  have nn_12 : 0 ≤ (192 * u * u1 * u2) * (x1 * x2) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hu0) hu1) hu2)
      (Int.mul_nonneg hx1 hx2)
  have nn_13 : 0 ≤ (24 * u * u1 * u2 * (u + 7)) * (x1 * x3) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hu0) hu1) hu2) hu7)
      (Int.mul_nonneg hx1 hx3)
  have nn_22 : 0 ≤ (48 * u * u1 * u1 * u2) * (x2 * x2) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hu0) hu1) hu1) hu2)
      (Int.mul_nonneg hx2 hx2)
  have nn_23 : 0 ≤ (24 * u * u1 * u1 * u2 * (u + 3)) * (x2 * x3) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hu0) hu1) hu1) hu2) hu3)
      (Int.mul_nonneg hx2 hx3)
  have nn_33 : 0 ≤ (36 * um1 * u1 * u1 * u2 * u2) * (x3 * x3) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hum1) hu1) hu1) hu2) hu2)
      (Int.mul_nonneg hx3 hx3)
  dsimp only [Ψjp, dΨ, Tu]
  rw [hc00, hc01, hc02, hc03, hc11, hc12, hc13, hc22, hc23, hc33] at hexp
  have hsplit33 : (c3 * c3 + 36 * um1 * u1 * u1 * u2 * u2) * (x3 * x3)
      = (c3 * c3) * (x3 * x3) + (36 * um1 * u1 * u1 * u2 * u2) * (x3 * x3) :=
    Int.add_mul _ _ _
  rw [hsplit33] at hexp
  omega
