-- Prove2me | solution 1 for Young.Hybrid.norm_orth_wHat_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:59:40.749002+00:00
-- url     : https://prove2.me/submissions/93364b6d-6dda-4aef-9321-0271226d73e1

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_9d.hex_47.Thm_Young_Hybrid_YWeight_continuous
import Theorems.hex_6a.hex_9f.Thm_Young_Hybrid_continuous_orthG
import Theorems.hex_1d.hex_21.Thm_Young_Hybrid_integrable_wHat_integrand
import Theorems.hex_df.hex_8f.Thm_Young_Hybrid_integral_w_mul_le
import Theorems.hex_43.hex_b8.Thm_Young_Hybrid_norm_orth_bilin_le
import Theorems.hex_d0.hex_de.Thm_Young_Hybrid_w_abs_div_eq_zero
import Mathlib

/-!
# Bilinear orthogonality (blueprint, Prop. 5.3, bounding the shifted integral)

Once the `δ`-factor is separated (`DeltaSep`), each piece of the shifted integral `S'_{≤Y}` is a
bilinear form `Σ_{x, y} 1[orth] A_x \bar{B_y} W(log(x₁y₂/(y₁x₂)))` with coefficients `A` and `B`
that depend on one pair each. This file turns such a form back into sums of `|Σ A λ|²`:

* `sum_lam1_bilin`: polarized orthogonality,
  `Σ_{ψ mod m} (Σ A λ_{ψ,t}) \bar{(Σ B λ_{ψ,t})} = φ(m) Σ_{x, y} 1[orth] A_x \bar B_y e^{itL}`.
* `norm_orth_bilin_le`: hence `φ(m) |Σ 1[orth] A \bar B e^{itL}| ≤ ½ Σ_ψ (|Σ Aλ|² + |Σ Bλ|²)`.
* `integral_w_mul_le`: the weight `w(|t|/T)` lives on `T/4 < |t| < 2T`, which is covered by the
  three dyadic ranges of heights `T/2`, `T` and `2T`.
* `norm_orth_wHat_le`: the `t`-integrated form, `φ(m) |Σ 1[orth] A \bar B W| ≤ B_w Σ_{U} ∫_U G`
  with `G = ½ Σ_ψ (|Σ Aλ|² + |Σ Bλ|²)`.
* `lam1_twist`: a primitive `χ` absorbed into the coefficients turns `λ_ψ` into `λ_{χψ}`, the
  form summed in `youngSum`.
* `norm_family_le`: summed over the primitive `χ` of modulus `q ∈ moduli R ℓ`, with weights
  `|κ_q| ≤ K`, the bilinear forms are at most `K B_w Σ_{U ∈ {T/2, T, 2T}} ½(Δ-form of A +
  Δ-form of A')` at `(R, ℓ, U, N)`. This is the Cauchy–Schwarz step of Prop. 5.3: no gcd
  parametrisation is needed.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid













theorem orthG_nonneg (m : ℕ) (N : ℝ) (A : ℕ × ℕ → ℂ) (t : ℝ) : 0 ≤ orthG m N A t := by
  unfold orthG; positivity















end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **The `t`-integrated bilinear bound**: with `G = ½ (orthG A + orthG B)`,
`φ(m) |Σ_{x,y} 1[orth] A_x \bar B_y W_T(L)| ≤ B (∫_{T/2} G + ∫_T G + ∫_{2T} G)`. -/
theorem solution (w : YWeight) {T B : ℝ} (hT : 0 < T) (hB : ∀ x, w.w x ≤ B)
    {m : ℕ} [NeZero m] (N : ℝ) (A A' : ℕ × ℕ → ℂ) :
    (m.totient : ℝ) * ‖∑ x ∈ pairs N, ∑ y ∈ pairs N,
        if orthCond m x y then A x * conj (A' y) * wHat w T (logRatio x y) else 0‖ ≤
      B * ((∫ t in dyadic (T / 2), (orthG m N A t + orthG m N A' t) / 2) +
        (∫ t in dyadic T, (orthG m N A t + orthG m N A' t) / 2) +
        ∫ t in dyadic (2 * T), (orthG m N A t + orthG m N A' t) / 2) := by
  classical
  set E : ℝ → ℂ := fun t ↦ ∑ x ∈ pairs N, ∑ y ∈ pairs N,
    if orthCond m x y then
      A x * conj (A' y) * Complex.exp ((t * logRatio x y : ℝ) * Complex.I)
    else 0 with hE
  have hint : ∀ x y : ℕ × ℕ, Integrable fun t : ℝ ↦ (w.w (|t| / T) : ℂ) *
      (if orthCond m x y then
        A x * conj (A' y) * Complex.exp ((t * logRatio x y : ℝ) * Complex.I) else 0) := by
    intro x y
    split_ifs
    · refine ((integrable_wHat_integrand w hT (logRatio x y)).const_mul (A x * conj (A' y))).congr
        (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only; ring
    · simp
  have hS : (∑ x ∈ pairs N, ∑ y ∈ pairs N,
        if orthCond m x y then A x * conj (A' y) * wHat w T (logRatio x y) else 0) =
      ∫ t, (w.w (|t| / T) : ℂ) * E t := by
    simp_rw [hE, mul_sum]
    rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint x y]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [integral_finsetSum _ fun y _ ↦ hint x y]
    refine sum_congr rfl fun y _ ↦ ?_
    split_ifs
    · unfold wHat
      rw [← integral_const_mul]
      congr 1; ext t; ring
    · simp
  have hG : Continuous fun t ↦ (orthG m N A t + orthG m N A' t) / 2 :=
    ((continuous_orthG m N A).add (continuous_orthG m N A')).div_const 2
  have hφ : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos m)
  have hpt : ∀ t, (m.totient : ℝ) * ‖(w.w (|t| / T) : ℂ) * E t‖ ≤
      w.w (|t| / T) * ((orthG m N A t + orthG m N A' t) / 2) := by
    intro t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w.nonneg _)]
    have := norm_orth_bilin_le (m := m) N t A A'
    calc (m.totient : ℝ) * (w.w (|t| / T) * ‖E t‖) = w.w (|t| / T) * ((m.totient : ℝ) * ‖E t‖) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (w.nonneg _)
  rw [hS]
  calc (m.totient : ℝ) * ‖∫ t, (w.w (|t| / T) : ℂ) * E t‖
      ≤ (m.totient : ℝ) * ∫ t, ‖(w.w (|t| / T) : ℂ) * E t‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hφ.le
    _ = ∫ t, (m.totient : ℝ) * ‖(w.w (|t| / T) : ℂ) * E t‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ t, w.w (|t| / T) * ((orthG m N A t + orthG m N A' t) / 2) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t ↦ by positivity) ?_
          (Filter.Eventually.of_forall hpt)
        refine ((w.continuous.comp (continuous_abs.div_const T)).mul hG).integrable_of_hasCompactSupport
          ?_
        refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * T)) (b := 2 * T)) fun t ht ↦ ?_
        have h : 2 * T ≤ |t| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with h' | h'
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        simp [w_abs_div_eq_zero w hT h]
    _ ≤ _ := integral_w_mul_le w hT hB hG fun t ↦
        div_nonneg (add_nonneg (orthG_nonneg _ _ _ _) (orthG_nonneg _ _ _ _)) zero_le_two
