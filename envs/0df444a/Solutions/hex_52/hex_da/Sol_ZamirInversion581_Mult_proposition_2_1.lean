-- Prove2me | solution 1 for ZamirInversion581.Mult.proposition_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:51:50.037625+00:00
-- url     : https://prove2.me/submissions/8ebd0108-9610-475b-bd09-66b9a71392e7

import Mathlib
import Definitions.hex_1c.hex_c7.Def_ZamirInversion581_Mult_Uniform
import Definitions.hex_ea.hex_8a.Def_ZamirInversion581_Mult_Inverter
import Definitions.hex_da.hex_db.Def_ZamirInversion581_Mult_Machine
import Definitions.hex_e5.hex_d1.Def_ZI581_FIN

set_option autoImplicit false

open ZamirInversion581.Mult

set_option maxRecDepth 100000 in
theorem solution :
    ∃ (c : ℝ) (a : ℕ), 0 < c ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
        ∃ P : Program F,
          ∀ (n : ℕ) (κ : ℝ) (I : InversionOracle F) (T : ℕ → NNReal),
            3 ≤ n → 0 < κ → κ ≤ 1 / 2 →
            1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess I n →
            1 - (1 : ℝ) / 10 ^ 6 ≤ inverterSuccess I (2 * n) →
            ∀ B C : Matrix (Fin n) (Fin n) F,
              let K : ℕ := ⌈1 / κ⌉₊
              ∃ N : ℕ,
                AllRunsHaltWithin n I P (multInput n [n, K] B C) N T
                  (c * (Real.log (2 * (n : ℝ) * (K : ℝ))) ^ a *
                    ((T n : ℝ) + (T (2 * n) : ℝ) + (n : ℝ) ^ 2)) ∧
                1 - κ ≤ outputProb n I P (multInput n [n, K] B C) N (B * C) :=
  ZamirInversion581.Mult.ZI.p21_thm
