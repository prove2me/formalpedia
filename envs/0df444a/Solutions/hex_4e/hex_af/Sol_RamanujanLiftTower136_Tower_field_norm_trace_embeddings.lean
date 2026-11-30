-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.field_norm_trace_embeddings
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:21:35.60454+00:00
-- url     : https://prove2.me/submissions/e6125f88-576c-4735-97f7-308be5e602b0

import Definitions.hex_0d.hex_4f.Def_RamanujanLiftTower136_Tower_Arithmetic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace RamanujanLiftTower136.Tower.NT136
open RamanujanLiftTower136.Tower

theorem trace_eq (x : F) : Algebra.trace ℚ F x = 2 * x.re := by
  have b0 : (QuadraticAlgebra.basis (17:ℚ) 0 : Fin 2 → F) 0 = 1 := by
    ext <;> simp [QuadraticAlgebra.basis, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have b1 : (QuadraticAlgebra.basis (17:ℚ) 0 : Fin 2 → F) 1 = ⟨0, 1⟩ := by
    ext <;> simp [QuadraticAlgebra.basis, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis 17 0), Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, b0, b1,
    QuadraticAlgebra.basis_repr_apply]
  simp
  ring

theorem norm_eq (x : F) : Algebra.norm ℚ x = x.re ^ 2 - 17 * x.im ^ 2 := by
  rw [Algebra.norm_apply, ← show (DistribSMul.toLinearMap ℚ F x) = Algebra.lmul ℚ F x from rfl,
    QuadraticAlgebra.det_toLinearMap_eq_norm]
  simp [QuadraticAlgebra.norm]; ring

theorem norm_tau (x : F) : ((Algebra.norm ℚ x : ℚ) : ℝ) = tauPlus x * tauMinus x := by
  rw [norm_eq]; unfold tauPlus tauMinus
  have h : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  push_cast; nlinarith [h]

theorem trace_tau (x : F) : ((Algebra.trace ℚ F x : ℚ) : ℝ) = tauPlus x + tauMinus x := by
  rw [trace_eq]; unfold tauPlus tauMinus; push_cast; ring

end RamanujanLiftTower136.Tower.NT136

open RamanujanLiftTower136.Tower in
theorem solution :
    (∀ x : F, ((Algebra.norm ℚ x : ℚ) : ℝ) = tauPlus x * tauMinus x) ∧
    (∀ x : F, ((Algebra.trace ℚ F x : ℚ) : ℝ) = tauPlus x + tauMinus x) ∧
    (∀ x : F, Algebra.norm ℚ x = x.re ^ 2 - 17 * x.im ^ 2) ∧
    (∀ x : F, Algebra.trace ℚ F x = 2 * x.re) :=
  ⟨RamanujanLiftTower136.Tower.NT136.norm_tau, RamanujanLiftTower136.Tower.NT136.trace_tau,
    RamanujanLiftTower136.Tower.NT136.norm_eq, RamanujanLiftTower136.Tower.NT136.trace_eq⟩
