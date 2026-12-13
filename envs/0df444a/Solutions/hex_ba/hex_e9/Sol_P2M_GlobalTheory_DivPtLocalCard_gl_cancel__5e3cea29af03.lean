-- Prove2me | solution 1 for P2M_GlobalTheory_DivPtLocalCard_gl_cancel__5e3cea29af03
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-13T15:41:43.036853+00:00
-- url     : https://prove2.me/submissions/8c08e76c-2ff0-46df-8046-e2008901c9ce

import Mathlib

open Matrix

theorem solution {k : Type} [Field k] {m n : ℕ} (b : GL (Fin m) k) (a : GL (Fin n) k)
    (Y : Matrix (Fin m) (Fin n) k) :
    (b⁻¹).1 * (b.1 * Y * (a⁻¹).1) * a.1 = Y := by
  have hb : (b⁻¹).1 * b.1 = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have ha : (a⁻¹).1 * a.1 = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc (b⁻¹).1 * (b.1 * Y * (a⁻¹).1) * a.1
      = (b⁻¹).1 * b.1 * Y * ((a⁻¹).1 * a.1) := by simp only [Matrix.mul_assoc]
    _ = (1 : Matrix (Fin m) (Fin m) k) * Y * (1 : Matrix (Fin n) (Fin n) k) := by rw [hb, ha]
    _ = Y := by simp
