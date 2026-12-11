-- Prove2me | solution 1 for FeigeMatrix.two_vec_all_d_halfspace_equiv
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:27:38.610467+00:00
-- url     : https://prove2.me/submissions/47d19fc7-3d21-4627-bbbb-9604f0cc2635

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem solution (d M lam c U V : Int) :
    (d * M - lam * U) * (c - V) + (d * M - lam * V) * (c - U) - lam * (c - U) * (c - V) =
    lam * (c - U) * (c - V) - (lam * c - d * M) * ((c - U) + (c - V)) := by
  have h1 : (d * M - lam * U) * (c - V) =
      (d * M - lam * c) * (c - V) + lam * (c - U) * (c - V) := by
    have : d * M - lam * U = (d * M - lam * c) + lam * (c - U) := by
      rw [Int.mul_sub]; omega
    rw [this, Int.add_mul]
  have h2 : (d * M - lam * V) * (c - U) =
      (d * M - lam * c) * (c - U) + lam * (c - V) * (c - U) := by
    have : d * M - lam * V = (d * M - lam * c) + lam * (c - V) := by
      rw [Int.mul_sub]; omega
    rw [this, Int.add_mul]
  have hcomm : lam * (c - V) * (c - U) = lam * (c - U) * (c - V) := by
    rw [Int.mul_assoc, Int.mul_comm (c - V) (c - U), ← Int.mul_assoc]
  have h3 : (d * M - lam * c) * (c - V) + (d * M - lam * c) * (c - U) =
      -((lam * c - d * M) * ((c - U) + (c - V))) := by
    have ha : (d * M - lam * c) * (c - V) + (d * M - lam * c) * (c - U) =
        (d * M - lam * c) * ((c - U) + (c - V)) := by
      rw [Int.mul_add]; omega
    have hb : d * M - lam * c = -(lam * c - d * M) := by omega
    rw [ha, hb, Int.neg_mul]
  rw [h1, h2, hcomm]
  omega
