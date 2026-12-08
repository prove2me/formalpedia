-- Prove2me | solution 1 for KDistinctLB.fact_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T13:48:02.725938+00:00
-- url     : https://prove2.me/submissions/74d4d14b-06c8-4c8e-84a1-e502981a5e3f

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem

namespace KDistinctLB

theorem kd_fact_3_5 {n q : ℕ} [NeZero q] {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]
    (P : HiddenProblem n q M I R) (i : Fin n) (c : ZMod q) (μ : M) :
    P.oracleY i c * P.Ups = P.Ups * oracleX i c ∧
      P.oracleY i c * P.UpsT μ = P.UpsT μ * oracleX i c := by
  constructor
  · ext j x
    simp only [HiddenProblem.oracleY, oracleX, Matrix.diagonal_mul, Matrix.mul_diagonal,
      HiddenProblem.Ups]
    split_ifs with h
    · subst h; ring
    · simp
  · ext j x
    simp only [HiddenProblem.oracleY, oracleX, Matrix.diagonal_mul, Matrix.mul_diagonal,
      HiddenProblem.UpsT]
    split_ifs with h
    · rw [h.2]; ring
    · simp

end KDistinctLB

theorem solution {n q : ℕ} [NeZero q] {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]
    (P : KDistinctLB.HiddenProblem n q M I R) (i : Fin n) (c : ZMod q) (μ : M) :
    P.oracleY i c * P.Ups = P.Ups * KDistinctLB.oracleX i c ∧
      P.oracleY i c * P.UpsT μ = P.UpsT μ * KDistinctLB.oracleX i c :=
  KDistinctLB.kd_fact_3_5 P i c μ
