-- Prove2me | solution 1 for CyclicForrelation.Even.multi_shift_identity
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-11-27T17:08:13.171143+00:00
-- url     : https://prove2.me/submissions/fac901e7-094b-4e7a-8d10-12c0eb045cb2

import Theorems.hex_10.hex_2c.Thm_CyclicForrelation_Even_hadamard_mul_self
import Theorems.hex_27.hex_f3.Thm_CyclicForrelation_Even_planted_operator_identity
import Definitions.hex_2c.hex_9e.Def_CyclicForrelation_Even_multiShift

open CyclicForrelation.Even

theorem solution (n m : ℕ) (hm : 2 ≤ m) (s : MultiShiftSeed n m) :
    cyclicTrace (constructionTwo s) = signValue s.2.2 ∧
    cyclicOperator (constructionTwo s) =
      signValue s.2.2 • (1 : Matrix (Cube n) (Cube n) ℝ) := by
  -- A constant phase oracle is a scalar matrix.
  have hD : phaseOracle (fun _ : Cube n => s.2.2) =
      signValue s.2.2 • (1 : Matrix (Cube n) (Cube n) ℝ) := by
    unfold phaseOracle
    rw [Matrix.smul_one_eq_diagonal]
  -- W = H D_σ H = σ H H = σ I.
  have hW : cyclicOperator (constructionTwo s) =
      signValue s.2.2 • (1 : Matrix (Cube n) (Cube n) ℝ) := by
    have h' : cyclicOperator (constructionTwo s) =
        hadamard n * phaseOracle (fun _ : Cube n => s.2.2) * hadamard n :=
      planted_operator_identity n m hm s.1 s.2.1 (fun _ => s.2.2)
    rw [h', hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hadamard_mul_self]
  refine ⟨?_, hW⟩
  -- T_{2m} = Tr(σ I) / N = σ.
  have hcard : Fintype.card (Cube n) = cubeSize n := by
    first
      | (simp [cubeSize]; done)
      | (simp [cubeSize, Fintype.card_fun, ZMod.card]; done)
      | (rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; rfl)
  have hN : (cubeSize n : ℝ) ≠ 0 := by
    have h : 0 < cubeSize n := by
      first
        | exact Nat.two_pow_pos n
        | (unfold cubeSize; positivity)
    exact_mod_cast h.ne'
  unfold cyclicTrace
  rw [hW, Matrix.trace_smul, Matrix.trace_one, hcard, smul_eq_mul, mul_div_assoc, div_self hN,
    mul_one]
