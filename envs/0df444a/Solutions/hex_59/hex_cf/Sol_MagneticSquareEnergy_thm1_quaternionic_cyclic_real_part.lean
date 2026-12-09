-- Prove2me | solution 1 for MagneticSquareEnergy.thm1_quaternionic_cyclic_real_part
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:34:47.261143+00:00
-- url     : https://prove2.me/submissions/3806be67-bd4a-4589-b8d1-bec8b9df8632

import Definitions.hex_13.hex_55.Def_MagneticSquareEnergyCore_8QER27

open MagneticSquareEnergy MagneticSquareEnergy.ZQuat

theorem solution (p q x y u v : ZQuat) :
    (ZQuat.mul p q).re = (ZQuat.mul q p).re ∧
    (ZQuat.mul (ZQuat.mul (ZQuat.mul x (ZQuat.conj y)) v) (ZQuat.conj u)).re =
    (ZQuat.mul (ZQuat.mul (ZQuat.conj u) x) (ZQuat.conj (ZQuat.mul (ZQuat.conj v) y))).re := by
  constructor
  · simp only [ZQuat.mul, ZQuat.re]
    have h1 : p.a * q.a = q.a * p.a := Int.mul_comm p.a q.a
    have h2 : p.b * q.b = q.b * p.b := Int.mul_comm p.b q.b
    have h3 : p.c * q.c = q.c * p.c := Int.mul_comm p.c q.c
    have h4 : p.d * q.d = q.d * p.d := Int.mul_comm p.d q.d
    omega
  · -- Prove Re(A * B) = Re(B * A) applied twice plus conj(p * q) = conj q * conj p
    have hcomm : ∀ r s : ZQuat, (ZQuat.mul r s).re = (ZQuat.mul s r).re := by
      intro r s
      simp only [ZQuat.mul, ZQuat.re]
      have h1 : r.a * s.a = s.a * r.a := Int.mul_comm r.a s.a
      have h2 : r.b * s.b = s.b * r.b := Int.mul_comm r.b s.b
      have h3 : r.c * s.c = s.c * r.c := Int.mul_comm r.c s.c
      have h4 : r.d * s.d = s.d * r.d := Int.mul_comm r.d s.d
      omega
    have hassoc : ∀ r s t : ZQuat, ZQuat.mul (ZQuat.mul r s) t = ZQuat.mul r (ZQuat.mul s t) := by
      intro r s t
      cases r; cases s; cases t
      simp only [ZQuat.mul, ZQuat.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
        omega
    have hconj_mul : ∀ r s : ZQuat, ZQuat.conj (ZQuat.mul r s) = ZQuat.mul (ZQuat.conj s) (ZQuat.conj r) := by
      intro r s
      cases r with | mk a1 b1 c1 d1 =>
      cases s with | mk a2 b2 c2 d2 =>
      simp only [ZQuat.conj, ZQuat.mul, ZQuat.mk.injEq, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Int.mul_comm a2 a1, Int.mul_comm b2 b1, Int.mul_comm c2 c1, Int.mul_comm d2 d1]
      · rw [Int.mul_comm a2 b1, Int.mul_comm b2 a1, Int.mul_comm c2 d1, Int.mul_comm d2 c1]; omega
      · rw [Int.mul_comm a2 c1, Int.mul_comm b2 d1, Int.mul_comm c2 a1, Int.mul_comm d2 b1]; omega
      · rw [Int.mul_comm a2 d1, Int.mul_comm b2 c1, Int.mul_comm c2 b1, Int.mul_comm d2 a1]; omega
    have hconj_conj : ∀ r : ZQuat, ZQuat.conj (ZQuat.conj r) = r := by
      intro r; cases r
      simp only [ZQuat.conj, Int.neg_neg]
    rw [hconj_mul, hconj_conj]
    rw [hcomm (ZQuat.mul (ZQuat.mul x (ZQuat.conj y)) v) (ZQuat.conj u)]
    rw [← hassoc, ← hassoc, hassoc (ZQuat.mul (ZQuat.conj u) x) (ZQuat.conj y) v]
