-- Prove2me | solution 1 for GlobalTheory.UnipKill.exists_nat_mul_isIntegral_iwasawa_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T04:46:42.984627+00:00
-- url     : https://prove2.me/submissions/686b65a2-c705-41cf-b66e-a11911ebd70e

import Mathlib

open NumberField

theorem solution (E : Type) [Field E] [NumberField E] (c : E) :
    ∃ a : ℕ, 0 < a ∧ IsIntegral ℤ ((a : E) * c) := by
  classical
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples ℤ ℚ ({c} : Finset E)
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy0, ?_⟩
  have hj := hy c (Finset.mem_singleton_self c)
  rw [zsmul_eq_mul] at hj
  have e : ((y.natAbs : ℕ) : E) * c = algebraMap ℤ E y.sign * ((y : E) * c) := by
    rw [eq_intCast, ← mul_assoc, ← Int.cast_mul, Int.sign_mul_self, Int.cast_natCast]
  rw [e]; exact isIntegral_algebraMap.mul hj

