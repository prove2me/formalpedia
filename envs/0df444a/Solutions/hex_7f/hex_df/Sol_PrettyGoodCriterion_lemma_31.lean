-- Prove2me | solution 1 for PrettyGoodCriterion.lemma_31
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:05:50.804207+00:00
-- url     : https://prove2.me/submissions/9d117c00-9577-4547-8c06-6d2946f1743d

import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Theorems.hex_c3.hex_0d.Thm_WildeQIT_Gentle_lemma_9_4_2
import Theorems.hex_11.hex_8a.Thm_ScalablePassiveQRAM_Device_trace_norm_toolkit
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


variable (norm_smul : ∀ {I : Type} [Fintype I] [DecidableEq I]
  (c : ℂ) (A : Matrix I I ℂ), WildeQIT.traceNorm (c • A) = ‖c‖ * WildeQIT.traceNorm A)
include gentle norm_smul in
private theorem substate_gentle {I : Type} [Fintype I] [DecidableEq I]
    (A E : Matrix I I ℂ) (hA : A.PosSemidef) (htr : A.trace.re ≤ 1)
    (hE : IsEffect E) :
    traceNorm (A - cfc Real.sqrt E * A * cfc Real.sqrt E) ≤
      2 * Real.sqrt (A * (1-E)).trace.re := by
  have hpos := Complex.nonneg_iff.mp hA.trace_nonneg
  by_cases ht0 : A.trace.re = 0
  · have hAz : A = 0 := hA.trace_eq_zero_iff.mp (by
      apply Complex.ext
      · simpa using ht0
      · simpa using hpos.2.symm)
    subst A
    simp [traceNorm, cfc_zero]
  · have ht : 0 < A.trace.re := lt_of_le_of_ne hpos.1 (Ne.symm ht0)
    let t := A.trace.re
    let ρ : Matrix I I ℂ := ((t⁻¹ : ℝ) : ℂ) • A
    have hAt : A.trace = (t : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa using hpos.2.symm
    have hρ : IsDensityMatrix ρ := by
      constructor
      · exact hA.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr ht.le))
      · simp only [ρ, Matrix.trace_smul, smul_eq_mul, hAt, ← Complex.ofReal_mul]
        simp [t, ht0]
    have hscaleA : (t : ℂ) • ρ = A := by
      simp only [ρ, smul_smul, ← Complex.ofReal_mul]
      simp [t, ht0]
    let S := cfc Real.sqrt E
    have hscale : A - S*A*S = (t : ℂ) • (ρ-S*ρ*S) := by
      calc
        _ = (t : ℂ) • ρ - S*((t : ℂ) • ρ)*S := by rw [hscaleA]
        _ = _ := by simp [smul_sub, Matrix.mul_smul, Matrix.smul_mul]
    have hnorm : traceNorm (A-S*A*S) = t * traceNorm (ρ-S*ρ*S) := by
      rw [hscale, traceNorm_eq_wilde, norm_smul, ← traceNorm_eq_wilde]
      congr 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have hloss : (ρ*(1-E)).trace.re = (A*(1-E)).trace.re / t := by
      simp only [ρ, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hb := density_gentle gentle ρ E hρ hE
    rw [hloss] at hb
    have hl0 := trace_mul_nonneg A (1-E) hA hE.2
    have hfrac : 0 ≤ (A*(1-E)).trace.re / t := div_nonneg hl0 ht.le
    have hs := Real.sq_sqrt hfrac
    have hs' := Real.sq_sqrt hl0
    have hid : t * ((A*(1-E)).trace.re / t) = (A*(1-E)).trace.re := by
      exact mul_div_cancel₀ _ (ne_of_gt ht)
    have hmul : t * (A*(1-E)).trace.re ≤ (A*(1-E)).trace.re :=
      mul_le_of_le_one_left hl0 htr
    have hsq : (t * Real.sqrt ((A*(1-E)).trace.re / t))^2 ≤
        (Real.sqrt (A*(1-E)).trace.re)^2 := by
      calc
        _ = t * (t * ((A*(1-E)).trace.re / t)) := by rw [mul_pow, hs]; ring
        _ = t * (A*(1-E)).trace.re := by rw [hid]
        _ ≤ (A*(1-E)).trace.re := hmul
        _ = _ := hs'.symm
    have hroot : t * Real.sqrt ((A*(1-E)).trace.re / t) ≤
        Real.sqrt (A*(1-E)).trace.re := by
      exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
    calc
      _ = t * traceNorm (ρ-S*ρ*S) := hnorm
      _ ≤ t * (2 * Real.sqrt ((A*(1-E)).trace.re / t)) :=
        mul_le_mul_of_nonneg_left hb ht.le
      _ ≤ _ := by linarith

private theorem twice_sqrt_le_sqrt_eight {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    2 * Real.sqrt x ≤ Real.sqrt (8*y) := by
  have hy := hx.trans hxy
  have h8 : 0 ≤ 8*y := mul_nonneg (by norm_num) hy
  have hx2 := Real.sq_sqrt hx
  have hy2 := Real.sq_sqrt h8
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow, hx2, hy2]
  nlinarith

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (A P : Matrix ι ι ℂ)
    (hA : A.PosSemidef) (hA1 : A.trace.re ≤ 1) (hP : P.IsHermitian) (hPP : P * P = P) :
    WildeQIT.traceNorm (A - P * A * P) ≤ 2 * Real.sqrt (A * (1 - P)).trace.re := by
  have hPpos : P.PosSemidef := by
    have hh := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [hP.eq, hPP] at hh
  have hQh : (1-P)ᴴ = 1-P := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq]
  have hQQ : (1-P)*(1-P) = 1-P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one, hPP]
    abel
  have hQpos : (1-P).PosSemidef := by
    have hh := Matrix.posSemidef_conjTranspose_mul_self (1-P)
    rwa [hQh, hQQ] at hh
  have hsqrt : cfc Real.sqrt P = P := by
    rw [← sqrt_bridge P hPpos]
    exact CFC.sqrt_unique hPP hPpos.nonneg
  have hb := substate_gentle WildeQIT.Gentle.lemma_9_4_2 (ScalablePassiveQRAM.Device.trace_norm_toolkit).2.1 A P hA hA1 ⟨hPpos,hQpos⟩
  rwa [hsqrt, traceNorm_eq_wilde] at hb
