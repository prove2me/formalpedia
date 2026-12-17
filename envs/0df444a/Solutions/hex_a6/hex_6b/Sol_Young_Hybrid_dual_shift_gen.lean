-- Prove2me | solution 1 for Young.Hybrid.dual_shift_gen
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:26:21.257516+00:00
-- url     : https://prove2.me/submissions/32045479-7d1f-43a7-a2fb-7b71e5ad56cd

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
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_54.hex_29.Thm_Young_Hybrid_differentiableOn_gammaFac_dual
import Theorems.hex_f6.hex_fd.Thm_Young_Hybrid_gammaFac_half
import Theorems.hex_e5.hex_76.Thm_Young_Hybrid_gauss_shift
import Theorems.hex_02.hex_39.Thm_Young_Hybrid_isOpen_lowerHP
import Theorems.hex_94.hex_6f.Thm_Young_Hybrid_norm_L0_strip
import Theorems.hex_51.hex_70.Thm_Young_Hybrid_norm_gammaFac_strip
import Theorems.hex_c1.hex_c4.Thm_Young_Hybrid_sqrt_mul_inv_eq
import Mathlib

set_option maxHeartbeats 1600000

/-!
# Möbius expansion of the Euler factors in the dual (Theorem 1.5, stage E)

`E(w) = ∏_{p | M} (1 - χ*(p) p^{-w}) = Σ_{t ⊆ {p | M}} (∏_{p ∈ t} -χ*(p)) g_t^{-w}`, `g_t = ∏_{p ∈ t} p`.
Expanding the numerator `E(s - iu) E'(s + iu)` of `R(s, u)` writes the dual factor `D` as a finite
combination of the numerator-free factors `D₀` at the shifted lengths `N / (g₁ g₂)`
(`dualFac_expand`). This is Young's `g`-variable, which lets each piece be truncated at its own
dual length.
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid































end Young.Hybrid



set_option maxHeartbeats 1600000
open Complex MeasureTheory Finset
open Young
open Young.Hybrid

/-- **Shifting a dual weight past `s = 1/2`**, for any factor `H` holomorphic on `Re s < 1` and
bounded on the strip. -/
theorem solution {q M : ℕ} [NeZero q] [NeZero M] {H : ℂ → ℂ}
    (hHd : DifferentiableOn ℂ H lowerHP) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {BH : ℝ}
    (hHb : ∀ s : ℂ, -ε ≤ s.re → s.re ≤ 1 - ε → ‖H s‖ ≤ BH) (u : ℝ) {N : ℝ}
    (hN : 0 < N) {x : ℕ} (hx : 0 < x) :
    (∫ t : ℝ, gwM (((-ε : ℝ) : ℂ) + t * I) *
        (dualFacH q M H u N (((-ε : ℝ) : ℂ) + t * I) *
          (x : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))))) =
      2 * Real.pi * (gwM ((1 / 2 : ℝ) : ℂ) * (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
          H (1 / 2) * (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2) +
        ∫ t : ℝ, gwM (((1 - ε : ℝ) : ℂ) + t * I) *
          (dualFacH q M H u N (((1 - ε : ℝ) : ℂ) + t * I) *
            (x : ℂ) ^ (-(1 - (((1 - ε : ℝ) : ℂ) + t * I)))) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hx0 : (x : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hx.ne'
  set X : ℝ := N * x with hXdef
  have hX : 0 < X := mul_pos hN hxR
  set L₀ := DirichletCharacter.LFunctionTrivChar M
  set L₁ := DirichletCharacter.LFunctionTrivChar₁ M with hL₁
  set Z : ℂ → ℂ := fun s ↦ (x : ℂ)⁻¹ * (H s * ((q : ℂ) ^ (1 - 2 * s) * gammaFac (1 - s) u)) *
    L₀ (2 * (1 - s)) with hZdef
  set E : ℂ → ℂ := fun s ↦ (x : ℂ)⁻¹ *
    (H s * ((q : ℂ) ^ (1 - 2 * s) * gammaFac (1 - s) u)) * (-(L₁ (2 * (1 - s))) / 2)
    with hEdef
  have key : ∀ s : ℂ, gwM s * (dualFacH q M H u N s * (x : ℂ) ^ (-(1 - s))) =
      gwM s * (X : ℂ) ^ s * Z s := by
    intro s
    have h1 : ((X : ℝ) : ℂ) ^ s = (N : ℂ) ^ s * (x : ℂ) ^ s := by
      rw [hXdef, ofReal_mul, mul_cpow_ofReal_nonneg hN.le hxR.le, ofReal_natCast]
    have h2 : (x : ℂ) ^ (-(1 - s)) = (x : ℂ) ^ s * (x : ℂ)⁻¹ := by
      rw [show -(1 - s) = s + (-1 : ℂ) by ring, cpow_add _ _ hx0, cpow_neg_one]
    rw [h1, h2]
    simp only [hZdef, dualFacH]
    ring
  simp only [key]
  have hZ : ∀ s ∈ lowerHP, s ≠ ((1 / 2 : ℝ) : ℂ) → Z s = (s - ((1 / 2 : ℝ) : ℂ))⁻¹ * E s + 0 := by
    intro s _ hs
    have h2 : 2 * (1 - s) ≠ 1 := fun h ↦ hs (by push_cast; linear_combination -h / 2)
    have hs' : s - ((1 / 2 : ℝ) : ℂ) ≠ 0 := sub_ne_zero.2 hs
    simp only [hZdef, hEdef, hL₁]
    dsimp only [DirichletCharacter.LFunctionTrivChar₁]
    rw [Function.update_of_ne h2, add_zero]
    field_simp
    push_cast
    ring
  have hE : DifferentiableOn ℂ E lowerHP := by
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
    have hL₁d : Differentiable ℂ L₁ := DirichletCharacter.differentiable_LFunctionTrivChar₁ M
    have hq' : Differentiable ℂ (fun s : ℂ ↦ (q : ℂ) ^ (1 - 2 * s)) := fun s ↦
      ((differentiableAt_const 1).sub (differentiableAt_id.const_mul 2)).const_cpow (Or.inl hq0)
    have hL' : Differentiable ℂ (fun s ↦ -(L₁ (2 * (1 - s))) / 2) := fun s ↦
      ((hL₁d _).comp s (by fun_prop)).neg.div_const 2
    exact ((differentiableOn_const _).mul (hHd.mul
      (hq'.differentiableOn.mul (differentiableOn_gammaFac_dual u)))).mul hL'.differentiableOn
  -- strip bound
  obtain ⟨Cg, hCg, hg⟩ := norm_gammaFac_strip hε hε2.le
  obtain ⟨CL, hCL, hL⟩ := norm_L0_strip M
  have hBH : 0 ≤ BH := le_trans (norm_nonneg _) (hHb (((-ε : ℝ)) : ℂ) (by simp) (by simp))
  have hbound : ∀ s : ℂ, -ε ≤ s.re → s.re ≤ 1 - ε → 1 ≤ |s.im| →
      ‖Z s‖ ≤ (BH * (q : ℝ) ^ (1 + 2 * ε) * (Cg * (1 + |u|) ^ 2) * CL) *
        (1 + |s.im|) ^ 4 := by
    intro s h1 h2 h3
    have hR : ‖H s‖ ≤ BH := hHb s h1 h2
    have hq : ‖(q : ℂ) ^ (1 - 2 * s)‖ ≤ (q : ℝ) ^ (1 + 2 * ε) := by
      rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q))]
      have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne q))
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by simp; linarith)
    have hxi : ‖(x : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hx)
    have hγ := hg s u (by linarith) h2
    have hL0 := hL s (by linarith) (by linarith) h3
    simp only [hZdef, norm_mul]
    have hy : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    calc ‖(x : ℂ)⁻¹‖ * (‖H s‖ * (‖(q : ℂ) ^ (1 - 2 * s)‖ * ‖gammaFac (1 - s) u‖)) *
          ‖L₀ (2 * (1 - s))‖
        ≤ 1 * (BH * ((q : ℝ) ^ (1 + 2 * ε) *
            (Cg * (1 + |u|) ^ 2 * (1 + |s.im|) ^ 2))) * (CL * (1 + |s.im|) ^ 2) := by
          gcongr
      _ = _ := by ring
  have hshift := gauss_shift (X := X) (σ₀ := -ε) (σ₁ := 1 - ε) (s₀ := 1 / 2) hX (by linarith)
    (by linarith) isOpen_lowerHP (fun s hs ↦ show s.re < 1 by linarith [hs.2]) hZ hE
    (differentiableOn_const 0) hbound
  rw [hshift]
  -- the residue
  have hres : L₁ (2 * (1 - 1 / 2)) = ∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹) := by
    rw [hL₁, show (2 : ℂ) * (1 - 1 / 2) = 1 by norm_num]
    dsimp only [DirichletCharacter.LFunctionTrivChar₁]
    rw [Function.update_self]
  have hγ : gammaFac (1 - 1 / 2) u = 1 := by
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]; exact gammaFac_half u
  have hsq := sqrt_mul_inv_eq hN hxR
  have hX2 : ((X : ℂ)) ^ (((1 / 2 : ℝ)) : ℂ) = (((N * x) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [hXdef, ofReal_cpow (by positivity)]
  have hNx : (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) = (((N / x) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [ofReal_cpow (by positivity)]
  have hEv : gwM ((1 / 2 : ℝ) : ℂ) * (X : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) * E ((1 / 2 : ℝ) : ℂ) =
      -(gwM ((1 / 2 : ℝ) : ℂ) * (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) *
        H (1 / 2) * (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2) := by
    rw [hX2, hNx, ← hsq]
    simp only [hEdef]
    have e : (((1 / 2 : ℝ)) : ℂ) = 1 / 2 := by push_cast; ring
    rw [e, hγ, hres, show (1 : ℂ) - 2 * (1 / 2) = 0 by norm_num, cpow_zero]
    push_cast
    ring
  rw [hEv]
  ring
