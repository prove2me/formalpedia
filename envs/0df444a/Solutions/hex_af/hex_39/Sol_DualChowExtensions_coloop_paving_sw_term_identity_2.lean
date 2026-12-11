-- Prove2me | solution 2 for DualChowExtensions.coloop_paving_sw_term_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:10:52.959053+00:00
-- url     : https://prove2.me/submissions/dc6208b0-6f36-4d29-acb6-021978f6ab21

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution (Φk φk Φj φj Φjp φjp : Int) :
    Φj * ((Φk - φk) * (Φj - φj - Φjp) + φk * (Φjp - φjp))
    = (Φk - φk) * (Φj - φj) * (Φj - Φjp)
      + Φjp * (φk * Φj - Φk * φj)
      + φk * (φj * Φjp - Φj * φjp) := by
  have hL :
      Φj * ((Φk - φk) * (Φj - φj - Φjp) + φk * (Φjp - φjp))
      = Φk * Φj * Φj - Φk * Φj * φj - Φk * Φj * Φjp
        - φk * Φj * Φj + φk * Φj * φj + φk * Φj * Φjp
        + φk * Φj * Φjp - φk * Φj * φjp := by
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
    have e1 : Φj * (Φk * Φj) = Φk * Φj * Φj := Int.mul_comm Φj (Φk * Φj)
    have e2 : Φj * (Φk * φj) = Φk * Φj * φj := by rw [← Int.mul_assoc, Int.mul_comm Φj Φk]
    have e3 : Φj * (Φk * Φjp) = Φk * Φj * Φjp := by rw [← Int.mul_assoc, Int.mul_comm Φj Φk]
    have e4 : Φj * (φk * Φj) = φk * Φj * Φj := Int.mul_comm Φj (φk * Φj)
    have e5 : Φj * (φk * φj) = φk * Φj * φj := by rw [← Int.mul_assoc, Int.mul_comm Φj φk]
    have e6 : Φj * (φk * Φjp) = φk * Φj * Φjp := by rw [← Int.mul_assoc, Int.mul_comm Φj φk]
    have e7 : Φj * (φk * φjp) = φk * Φj * φjp := by rw [← Int.mul_assoc, Int.mul_comm Φj φk]
    rw [e1, e2, e3, e4, e5, e6, e7]
    omega
  have hR :
      (Φk - φk) * (Φj - φj) * (Φj - Φjp)
      + Φjp * (φk * Φj - Φk * φj)
      + φk * (φj * Φjp - Φj * φjp)
      = Φk * Φj * Φj - Φk * Φj * φj - Φk * Φj * Φjp
        - φk * Φj * Φj + φk * Φj * φj + φk * Φj * Φjp
        + φk * Φj * Φjp - φk * Φj * φjp := by
    simp only [Int.mul_sub, Int.sub_mul]
    have f1 : Φk * φj * Φj = Φk * Φj * φj := by
      rw [Int.mul_assoc, Int.mul_comm φj Φj, ← Int.mul_assoc]
    have f2 : φk * φj * Φj = φk * Φj * φj := by
      rw [Int.mul_assoc, Int.mul_comm φj Φj, ← Int.mul_assoc]
    have f3 : Φjp * (φk * Φj) = φk * Φj * Φjp := Int.mul_comm _ _
    have f4 : Φjp * (Φk * φj) = Φk * φj * Φjp := Int.mul_comm _ _
    have f5 : φk * (φj * Φjp) = φk * φj * Φjp := (Int.mul_assoc _ _ _).symm
    have f6 : φk * (Φj * φjp) = φk * Φj * φjp := (Int.mul_assoc _ _ _).symm
    rw [f1, f2, f3, f4, f5, f6]
    omega
  rw [hL, hR]
