-- Prove2me | solution 1 for Young.Hybrid.pairKernel_shift
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:06:04.827367+00:00
-- url     : https://prove2.me/submissions/7a5f4f5b-a7c5-4094-87ca-c6ad074d178a

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_2b.hex_0f.Thm_Young_Hybrid_LFunction_growth
import Theorems.hex_e5.hex_76.Thm_Young_Hybrid_gauss_shift
import Theorems.hex_9e.hex_bf.Thm_Young_Hybrid_pairKernel_mellin
import Mathlib

/-!
# The pair kernel and its Mellin form (Theorem 1.5, stage E)

For a Dirichlet character `χ` mod `M`, `u ∈ ℝ` and `N > 0`, the *pair kernel* is
`K_χ(u) = Σ_{m,n ≥ 1} w(mn/N) χ(m) \bar χ(n) (m/n)^{iu}`.
After opening the square in `S_∞`, each pair of family members contributes `K_ξ(t₂ - t₁)` with
`ξ = \bar ψ₁ ψ₂`. Mellin inversion gives (`pairKernel_mellin`)
`K_χ(u) = (1/2π) ∫ w̃(2 + it) N^{2+it} L(2 + it - iu, χ) L(2 + it + iu, χ⁻¹) dt`.
-/

open Complex MeasureTheory

namespace Young.Hybrid















/-! ### Shifting to `Re s = -ε` off the diagonal -/

theorem norm_LFunction_shift_le {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℂ) (v : ℝ), -1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖χ.LFunction (s + (v : ℂ) * I)‖ ≤ C * (3 + |v|) ^ 2 * (1 + |s.im|) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := LFunction_growth hχ
  refine ⟨C, hC, fun s v h1 h2 ↦ ?_⟩
  have hre : -1 / 2 ≤ (s + (v : ℂ) * I).re := by simpa using h1
  refine (hb _ hre).trans ?_
  have hn : 1 + ‖s + (v : ℂ) * I‖ ≤ (3 + |v|) * (1 + |s.im|) := by
    have := Complex.norm_le_abs_re_add_abs_im (s + (v : ℂ) * I)
    simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at this
    have hr : |s.re| ≤ 2 := abs_le.2 ⟨by linarith, h2⟩
    have := abs_add_le s.im v
    nlinarith [abs_nonneg s.im, abs_nonneg v]
  calc C * (1 + ‖s + (v : ℂ) * I‖) ^ 2 ≤ C * ((3 + |v|) * (1 + |s.im|)) ^ 2 := by
        gcongr
    _ = C * (3 + |v|) ^ 2 * (1 + |s.im|) ^ 2 := by ring



/-! ### The functional equation on `Re s = -ε` -/







end Young.Hybrid



open Complex MeasureTheory
open Young
open Young.Hybrid

/-- **Off the diagonal the pair kernel lives on `Re s = -ε`.** -/
theorem solution {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ : χ ≠ 1) (u : ℝ)
    {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    pairKernel χ u N = 1 / (2 * Real.pi) * ∫ t : ℝ, gwM ((-ε : ℝ) + t * I) *
      (N : ℂ) ^ ((-ε : ℝ) + t * I) *
        (χ.LFunction ((-ε : ℝ) + t * I - (u : ℂ) * I) *
          χ⁻¹.LFunction ((-ε : ℝ) + t * I + (u : ℂ) * I)) := by
  rw [pairKernel_mellin χ u hN]
  have hχ' : χ⁻¹ ≠ 1 := fun h ↦ hχ (inv_eq_one.1 h)
  obtain ⟨C₁, hC₁, h₁⟩ := norm_LFunction_shift_le hχ
  obtain ⟨C₂, hC₂, h₂⟩ := norm_LFunction_shift_le hχ'
  set Z : ℂ → ℂ := fun s ↦ χ.LFunction (s - (u : ℂ) * I) * χ⁻¹.LFunction (s + (u : ℂ) * I)
  have hZd : Differentiable ℂ Z := fun s ↦
    ((DirichletCharacter.differentiable_LFunction hχ).comp (differentiable_id.sub_const _) s).mul
      ((DirichletCharacter.differentiable_LFunction hχ').comp (differentiable_id.add_const _) s)
  have hshift := gauss_shift (X := N) (σ₀ := -ε) (σ₁ := 2) (s₀ := 1) hN (by linarith)
    (by norm_num) isOpen_univ (Set.subset_univ _) (Z := Z) (E := 0) (F := Z)
    (fun s _ _ ↦ by simp) (differentiableOn_const 0) hZd.differentiableOn
    (K := C₁ * (3 + |u|) ^ 2 * (C₂ * (3 + |u|) ^ 2)) (A := 4) (fun s h1 h2 _ ↦ by
      have e1 : s - (u : ℂ) * I = s + ((-u : ℝ) : ℂ) * I := by push_cast; ring
      have a1 := h₁ s (-u) (by linarith) h2
      have a2 := h₂ s u (by linarith) h2
      rw [abs_neg] at a1
      simp only [Z, e1, norm_mul]
      calc ‖χ.LFunction (s + ((-u : ℝ) : ℂ) * I)‖ * ‖χ⁻¹.LFunction (s + (u : ℂ) * I)‖
          ≤ (C₁ * (3 + |u|) ^ 2 * (1 + |s.im|) ^ 2) * (C₂ * (3 + |u|) ^ 2 * (1 + |s.im|) ^ 2) :=
            mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
        _ = _ := by ring)
  simp only [Pi.zero_apply, mul_zero, zero_add] at hshift
  simp only [Z] at hshift
  rw [hshift]
