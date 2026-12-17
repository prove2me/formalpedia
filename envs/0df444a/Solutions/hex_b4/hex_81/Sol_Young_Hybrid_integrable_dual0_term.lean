-- Prove2me | solution 1 for Young.Hybrid.integrable_dual0_term
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:24:49.926981+00:00
-- url     : https://prove2.me/submissions/1c28252c-464a-42b0-8618-2d2f8403d4c1

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_53.hex_27.Thm_Young_Hybrid_continuous_eulerFac_comp
import Theorems.hex_79.hex_5b.Thm_Young_Hybrid_continuous_gammaFac_dual
import Theorems.hex_f3.hex_91.Thm_Young_Hybrid_dualFac0_eq
import Theorems.hex_a8.hex_b5.Thm_Young_Hybrid_eulerFac_ne_zero
import Theorems.hex_4f.hex_5d.Thm_Young_Hybrid_integrable_gwM_mul
import Theorems.hex_a1.hex_0b.Thm_Young_Hybrid_norm_H0_le_one
import Theorems.hex_1f.hex_1e.Thm_Young_Hybrid_norm_LFunctionTrivChar_two_le
import Theorems.hex_f9.hex_f2.Thm_Young_Hybrid_norm_gammaFac_dual_le
import Theorems.hex_c0.hex_d3.Thm_Young_Hybrid_zeta2_nonneg
import Mathlib

/-!
# The split of an off-diagonal pair kernel (Theorem 1.5, stage E)

Combining the dual expansion, the Möbius expansion of the Euler factors and the shift past
`s = 1/2`, an off-diagonal pair kernel is the elementary polar term plus three error pieces
(`pairKernel_split`).
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid

theorem continuous_dualFac0_line {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q)
    (u : ℝ) {N : ℝ} (hN : 0 < N) {σ : ℝ} (hσ : σ < 1 / 2) :
    Continuous fun t : ℝ ↦ dualFac0 q M χs u N ((σ : ℂ) + t * I) := by
  unfold dualFac0
  have hN0 : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN.ne'
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have c1 : Continuous fun t : ℝ ↦ (N : ℂ) ^ ((σ : ℂ) + t * I) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hN0)
  have c2 : Continuous fun t : ℝ ↦ (q : ℂ) ^ (1 - 2 * ((σ : ℂ) + t * I)) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hq0)
  have c3 := continuous_gammaFac_dual (σ := σ) (by linarith) u
  have c4 : Continuous fun t : ℝ ↦
      DirichletCharacter.LFunctionTrivChar M (2 * (1 - ((σ : ℂ) + t * I))) := by
    rw [continuous_iff_continuousAt]
    intro t
    refine ((DirichletCharacter.differentiableAt_LFunction _ _ (Or.inl fun h ↦ ?_)).continuousAt).comp
      (f := fun t : ℝ ↦ 2 * (1 - ((σ : ℂ) + t * I))) (by fun_prop)
    have := congrArg Complex.re h
    simp at this
    linarith
  refine Continuous.div ((c1.mul (c2.mul c3)).mul c4)
    ((continuous_eulerFac_comp M χs (by fun_prop)).mul
      (continuous_eulerFac_comp M χs⁻¹ (by fun_prop))) fun t ↦ mul_ne_zero ?_ ?_
  · exact eulerFac_ne_zero M χs (by simp; linarith)
  · exact eulerFac_ne_zero M χs⁻¹ (by simp; linarith)

theorem norm_dualFac0_line_le {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u N ε t : ℝ), 0 < N → 0 < ε → ε ≤ 1 / 2 →
      ‖dualFac0 q M χs u N (((-ε : ℝ) : ℂ) + t * I)‖ ≤
        C * N ^ (-ε) * (q : ℝ) ^ (1 + 2 * ε) * (1 + |u|) ^ 2 * (1 + |t|) ^ 2 := by
  obtain ⟨Cg, hCg, hg⟩ := norm_gammaFac_dual_le
  refine ⟨4 ^ #M.primeFactors * Cg * zeta2, by have := zeta2_nonneg; positivity,
    fun u N ε t hN hε hε2 ↦ ?_⟩
  set s : ℂ := ((-ε : ℝ) : ℂ) + t * I
  have hsre : s.re = -ε := by simp [s]
  rw [dualFac0_eq]
  unfold dualFacH
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have a1 : ‖(N : ℂ) ^ s‖ = N ^ (-ε) := by
    rw [norm_cpow_eq_rpow_re_of_pos hN, hsre]
  have a2 : ‖H0 M χs u s‖ ≤ 4 ^ #M.primeFactors := norm_H0_le_one M χs u (by rw [hsre]; linarith)
  have a3 : ‖(q : ℂ) ^ (1 - 2 * s)‖ = (q : ℝ) ^ (1 + 2 * ε) := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q))]
    congr 1
    simp [s]
  have a4 := hg (-ε) t u (by linarith) (by linarith)
  have hP : 1 ≤ (1 + |t|) * (1 + |u|) := by
    nlinarith [abs_nonneg t, abs_nonneg u]
  have a4' : ‖gammaFac (1 - s) u‖ ≤ Cg * ((1 + |t|) * (1 + |u|)) ^ 2 := by
    refine a4.trans (mul_le_mul_of_nonneg_left ?_ hCg)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hP (by push_cast; linarith)
  have a5 : ‖DirichletCharacter.LFunctionTrivChar M (2 * (1 - s))‖ ≤ zeta2 :=
    norm_LFunctionTrivChar_two_le M (by simp [s]; linarith)
  rw [a1, a3]
  calc N ^ (-ε) * ‖H0 M χs u s‖ * ((q : ℝ) ^ (1 + 2 * ε) * ‖gammaFac (1 - s) u‖) *
        ‖DirichletCharacter.LFunctionTrivChar M (2 * (1 - s))‖
      ≤ N ^ (-ε) * 4 ^ #M.primeFactors * ((q : ℝ) ^ (1 + 2 * ε) *
          (Cg * ((1 + |t|) * (1 + |u|)) ^ 2)) * zeta2 := by
        gcongr
    _ = _ := by ring



/-! ### The dual weights -/













/-! ### Splitting a `tsum` along a finite set -/











/-! ### Truncation -/













end Young.Hybrid



open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem solution {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q)
    (u : ℝ) {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {x : ℕ} (hx : 0 < x) :
    Integrable fun t : ℝ ↦ gwM (((-ε : ℝ) : ℂ) + t * I) *
      (dualFac0 q M χs u N (((-ε : ℝ) : ℂ) + t * I) *
        (x : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I)))) := by
  obtain ⟨C, hC, hb⟩ := norm_dualFac0_line_le (M := M) χs
  have hx0 : (x : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hx.ne'
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  refine integrable_gwM_mul ((continuous_dualFac0_line χs u hN (by linarith)).mul
    (Continuous.const_cpow (by fun_prop) (Or.inl hx0)))
    (K := C * N ^ (-ε) * (q : ℝ) ^ (1 + 2 * ε) * (1 + |u|) ^ 2) (A := 2) fun t ↦ ?_
  rw [norm_mul, norm_natCast_cpow_of_pos hx]
  have h1 : (x : ℝ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1 (by simp; linarith)
  calc ‖dualFac0 q M χs u N (((-ε : ℝ) : ℂ) + t * I)‖ *
        (x : ℝ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))).re
      ≤ (C * N ^ (-ε) * (q : ℝ) ^ (1 + 2 * ε) * (1 + |u|) ^ 2 * (1 + |t|) ^ 2) * 1 :=
        mul_le_mul (hb u N ε t hN hε hε2) h1 (by positivity) (by positivity)
    _ = _ := by ring
