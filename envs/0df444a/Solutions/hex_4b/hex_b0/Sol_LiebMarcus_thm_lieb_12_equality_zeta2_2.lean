-- Prove2me | solution 2 for LiebMarcus.thm_lieb_12_equality_zeta2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:43:52.040814+00:00
-- url     : https://prove2.me/submissions/609b139a-4a68-492e-8cac-e829b391c73d

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (d e : Int) :
    let D := d * d
    let b1 : GInt := ⟨e * d, 0⟩
    let b2 : GInt := ⟨-(e * d), 0⟩
    let c : GInt := ⟨d * d - 2 * e * e, 0⟩
    let s := b1.normSq + b2.normSq
    let R := 2 * (GInt.mul (GInt.mul (GInt.conj b1) b2) c).re
    let X := D * s + R
    D * X = s * s := by
  intro D b1 b2 c s R X
  have hed : (e * d) * (e * d) = (e * e) * (d * d) := by
    rw [Int.mul_assoc e d (e * d), ← Int.mul_assoc d e d, Int.mul_comm d e,
        Int.mul_assoc e d d, ← Int.mul_assoc e e (d * d)]
  have hs : s = 2 * ((e * e) * (d * d)) := by
    dsimp only [s, b1, b2, GInt.normSq]
    rw [Int.neg_mul_neg, hed]
    omega
  have hR : R = -(2 * ((e * e) * (d * d)) * (d * d - 2 * e * e)) := by
    dsimp only [R, b1, b2, c, GInt.mul, GInt.conj]
    simp only [Int.mul_zero, Int.sub_zero]
    rw [Int.mul_neg, hed, Int.neg_mul, Int.mul_neg, ← Int.mul_assoc 2]
  have hX : X = 4 * ((e * e) * (d * d)) * (e * e) := by
    dsimp only [X, D]
    rw [hs, hR, Int.mul_sub]
    have h1 : d * d * (2 * (e * e * (d * d))) = 2 * (e * e * (d * d)) * (d * d) :=
      Int.mul_comm _ _
    have h2 : 2 * (e * e * (d * d)) * (2 * e * e) = 4 * (e * e * (d * d)) * (e * e) := by
      have e1 : 2 * e * e = 2 * (e * e) := Int.mul_assoc 2 e e
      rw [e1, ← Int.mul_assoc (2 * (e * e * (d * d))) 2 (e * e)]
      have e2 : 2 * (e * e * (d * d)) * 2 = 4 * (e * e * (d * d)) := by omega
      rw [e2]
    omega
  rw [hX, hs]
  dsimp only [D]
  have hL : d * d * (4 * (e * e * (d * d)) * (e * e)) =
      4 * ((e * e * (d * d)) * (e * e * (d * d))) := by
    let u := e * e * (d * d)
    show d * d * (4 * u * (e * e)) = 4 * (u * u)
    have e1 : d * d * (4 * u * (e * e)) = 4 * u * ((e * e) * (d * d)) := by
      rw [Int.mul_comm (d * d), Int.mul_assoc (4 * u) (e * e) (d * d)]
    rw [e1]
    exact Int.mul_assoc 4 u u
  have hR' : 2 * (e * e * (d * d)) * (2 * (e * e * (d * d))) =
      4 * ((e * e * (d * d)) * (e * e * (d * d))) := by
    let u := e * e * (d * d)
    show 2 * u * (2 * u) = 4 * (u * u)
    rw [Int.mul_assoc 2 u (2 * u), Int.mul_left_comm u 2 u, ← Int.mul_assoc 2 2 (u * u)]
    rfl
  omega
