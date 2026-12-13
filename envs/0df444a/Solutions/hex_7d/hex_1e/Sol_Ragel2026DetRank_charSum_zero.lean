-- Prove2me | solution 1 for Ragel2026DetRank.charSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:21:01.065495+00:00
-- url     : https://prove2.me/submissions/0ef72691-2cfd-420f-a005-58f3c1e331a2

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib
open Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem solution {n : ℕ} : charSum (0 : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
  unfold charSum
  simp only [Matrix.zero_mul, Matrix.trace_zero, sgn, ZMod.val_zero, pow_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  have : (Fintype.card (GL (Fin n) (ZMod 2)) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp


