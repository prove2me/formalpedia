-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P05.gentle_measurement
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:04:14.294033+00:00
-- url     : https://prove2.me/submissions/74a84b7b-3e5f-4296-89fe-98e31b2df74c

import Definitions.hex_98.hex_61.Def_QAlgorithms_Papers_Independent_Intakethird100_P05
import Theorems.hex_c3.hex_0d.Thm_WildeQIT_Gentle_lemma_9_4_2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

set_option autoImplicit false
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder
open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P60 (Mat)
open QAlgorithms.Papers.Independent.Dependency50.P28 (tr)

private theorem sqrt_bridge {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.PosSemidef) : CFC.sqrt A = cfc Real.sqrt A := by
  rw [CFC.sqrt_eq_real_sqrt A hA.nonneg]
  exact cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)

private theorem traceNorm_eq_wilde {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) : QAlgorithms.traceNorm A = WildeQIT.traceNorm A := by
  unfold QAlgorithms.traceNorm WildeQIT.traceNorm
  rw [sqrt_bridge _ (Matrix.posSemidef_conjTranspose_mul_self A)]

private theorem trace_mul_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let S := CFC.sqrt B
  have hS : Sᴴ = S := by
    change star (CFC.sqrt B) = CFC.sqrt B
    exact (CFC.sqrt_nonneg B).star_eq
  have hp := (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same S).trace_nonneg).1
  rw [hS, Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self B hB.nonneg,
    Matrix.trace_mul_comm B A] at hp
  exact hp

variable (gentle : ∀ {I : Type} [Fintype I] [DecidableEq I] (ρ E : Matrix I I ℂ),
 WildeQIT.IsDensityOperator ρ → E.PosSemidef → (1-E).PosSemidef →
 ∀ ε : ℝ, 0≤ε → ε≤1 → 1-ε≤(E*ρ).trace.re →
 WildeQIT.traceNorm (ρ-CFC.sqrt E*ρ*CFC.sqrt E) ≤ 2*Real.sqrt ε)
include gentle in
private theorem density_gentle {I : Type} [Fintype I] [DecidableEq I]
    (ρ E : Matrix I I ℂ) (hρ : IsDensityMatrix ρ) (hE : IsEffect E) :
    traceNorm (ρ - cfc Real.sqrt E * ρ * cfc Real.sqrt E) ≤
      2 * Real.sqrt (ρ * (1-E)).trace.re := by
  have h0 := trace_mul_nonneg ρ (1-E) hρ.1 hE.2
  have hpos := trace_mul_nonneg E ρ hE.1 hρ.1
  have htr : (ρ*(1-E)).trace.re = 1 - (E*ρ).trace.re := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hρ.2,
      Complex.sub_re, Complex.one_re, Matrix.trace_mul_comm ρ E]
  have hb := gentle ρ E hρ hE.1 hE.2 ((ρ*(1-E)).trace.re)
    h0 (by rw [htr]; linarith) (by rw [htr]; linarith)
  rw [traceNorm_eq_wilde, ← sqrt_bridge E hE.1]
  exact hb



variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

theorem solution (rho E : Mat I) (hrho : IsDensityMatrix rho)
    (hE : IsEffect E) :
    traceNorm (rho - cfc Real.sqrt E * rho * cfc Real.sqrt E) ≤
      2 * Real.sqrt (tr (rho * (1 - E))) := by
  exact density_gentle WildeQIT.Gentle.lemma_9_4_2 rho E hrho hE
