-- Prove2me | solution 1 for NullConeFourPointClock.clock_admitted_rank_certificate
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T15:21:26.259131+00:00
-- url     : https://prove2.me/submissions/a2e131c6-3522-4a6b-98f8-86e927affe3a

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Abel

open scoped Matrix MatrixOrder ComplexOrder

theorem solution {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (P R : Matrix m m ℂ) (V : Matrix m n ℂ) (b : ℝ)
    (hP : Pᴴ = P) (hP2 : P * P = P) (hb : b < 1)
    (hR : (b • (1 : Matrix m m ℂ) + (1 - b) • P - R).PosSemidef)
    (hmargin : (Vᴴ * R * V - b • (Vᴴ * V)).PosDef) :
    let A := Vᴴ * P * V
    let M := Vᴴ * R * V - b • (Vᴴ * V)
    ((1 - b) • A - M).PosSemidef ∧ A.PosDef ∧
      Function.Injective (P * V).mulVec ∧
      (P * V).rank = Fintype.card n ∧ Fintype.card n ≤ P.rank := by
  classical
  let A := Vᴴ * P * V
  let M := Vᴴ * R * V - b • (Vᴴ * V)
  have hc : 0 < 1 - b := sub_pos.mpr hb
  have hcompressed : ((1 - b) • A - M).PosSemidef := by
    have h := hR.conjTranspose_mul_mul_same V
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one] at h
    have hidentity : (1 - b) • A - M = b • (Vᴴ * V) + (1 - b) • A - Vᴴ * R * V := by
      dsimp only [M]
      abel
    simpa only [hidentity] using h
  have hscaled : ((1 - b) • A).PosDef := by
    have h := (show M.PosDef from hmargin).add_posSemidef hcompressed
    rwa [show M + ((1 - b) • A - M) = (1 - b) • A by abel] at h
  have hA : A.PosDef := by
    simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using hscaled.smul (inv_pos.mpr hc)
  have hgram : (P * V)ᴴ * (P * V) = A := by
    dsimp only [A]
    rw [Matrix.conjTranspose_mul, hP, Matrix.mul_assoc Vᴴ P (P * V),
      ← Matrix.mul_assoc P P V, hP2, ← Matrix.mul_assoc]
  have hInjective : Function.Injective (P * V).mulVec := by
    intro x y hxy
    apply Matrix.mulVec_injective_of_isUnit hA.isUnit
    rw [← hgram]
    simpa only [Matrix.mulVec_mulVec] using congrArg ((P * V)ᴴ).mulVec hxy
  have hRank : (P * V).rank = Fintype.card n := by
    have h := Matrix.rank_of_isUnit A hA.isUnit
    rwa [← hgram, Matrix.rank_conjTranspose_mul_self] at h
  refine ⟨hcompressed, hA, hInjective, hRank, ?_⟩
  rw [← hRank]
  exact Matrix.rank_mul_le_left P V
