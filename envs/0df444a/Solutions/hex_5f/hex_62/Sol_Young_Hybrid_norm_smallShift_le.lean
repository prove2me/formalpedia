-- Prove2me | solution 1 for Young.Hybrid.norm_smallShift_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:27:16.169926+00:00
-- url     : https://prove2.me/submissions/1d0b2898-ca9a-4088-9a98-f8839d977ba8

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
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_68.hex_c2.Thm_Young_Hybrid_integrable_phiLine
import Theorems.hex_84.hex_14.Thm_Young_Hybrid_norm_kappa_le
import Theorems.hex_f3.hex_58.Thm_Young_Hybrid_norm_shiftH_le
import Theorems.hex_be.hex_4e.Thm_Young_Hybrid_smallShift_eq
import Theorems.hex_3e.hex_21.Thm_Young_Hybrid_sum_r_le
import Theorems.hex_83.hex_b0.Thm_Young_Hybrid_sum_sepCoeff_le
import Mathlib

/-!
# Bounding the shifted integral `S'_{≤Y}` (blueprint, Prop. 5.3)

* `sum_allPrim_dyadic`: a sum over primitive characters of conductor `c ≤ M`, `(c, ℓ) = 1`,
  splits into the dyadic families `primFam (2^j) ℓ`, `j ≤ ⌈log₂ M⌉`.
* `norm_piece_le`: each `(r, S)`-piece of `H(y)` is bounded by `norm_family_le` and the
  `Δ`-bounds at `(2^j, rk, U, N)`.
* `norm_shiftH_le`: the pointwise bound for `H(y)`, uniform in `y`.
* `div_totient_le_rpow`, `norm_kappa_le`, `clog_add_one_le`, `sum_r_le`: the counting bounds
  (`n/φ(n) ≪ n^ε`, `|κ| ≪ Q^ε Y^{2ε}`, `log ≪ M^ε`, smooth `r` cost `(Yk)^{3ε}`).
* `norm_smallShift_le`: **the shifted integral is acceptable**,
  `|S'_{≤Y}| ≪ Q^ε Y^{2ε} (Yk)^{3ε} (kN)^{3ε} D ‖α‖²` when `Δ(2^j, rk, U, N) ≤ D` for all
  `k`-smooth `r ≤ Y`, `2^j ≤ 2Y/r` and `U ∈ {T/2, T, 2T}`. In the application `Y ≍ N/(QkT)` up
  to `(QkTN)^{O(ε)}`, so `R²ℓU ≤ 8Y²kT` is the `Δ'` constraint at `N/(kQT)` up to the window.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid































end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **Prop 5.3, the shifted integral is acceptable**: if `Δ(2^j, rk, U, N) ≤ D` for every
`k`-smooth `r ≤ Y`, every `2^j ≤ 2Y/r` and the heights `U ∈ {T/2, T, 2T}`, then
`|S'_{≤Y}| ≪_{w,ε} Q^ε Y^{2ε} (Yk)^{3ε} (kN)^{3ε} D ‖α‖²`. -/
theorem solution (w : YWeight) {ε B : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hB : ∀ x, w.w x ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q T N Y D : ℝ) (k : ℕ) (α : ℕ × ℕ → ℂ), 1 ≤ k → 0 < T → 0 < Q →
      0 ≤ N → 1 ≤ Y → Y ≤ 2 * Q → 0 ≤ D →
      (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ Y → (∀ p, p.Prime → p ∣ r → p ∣ k) →
        ∀ j : ℕ, (2 : ℝ) ^ j ≤ 2 * Y / r → ∀ U : ℝ, (U = T / 2 ∨ U = T ∨ U = 2 * T) →
          YoungBound allΘ (2 ^ j) (r * k) U N D) →
      ‖smallPart w Q T N Y k α (shiftF w Q ε k)‖ ≤
        C * Q ^ ε * Y ^ (2 * ε) * (Y * k) ^ (3 * ε) * ((k : ℝ) * N) ^ (3 * ε) * D *
          ∑ u ∈ pairs N, ‖α u‖ ^ 2 := by
  obtain ⟨Kκ, hKκ, hκ⟩ := norm_kappa_le hε hε1.le
  obtain ⟨K₃, hK₃, h₃⟩ := sum_sepCoeff_le hε
  obtain ⟨Kr, hKr, hr⟩ := sum_r_le hε hε1.le
  have hB0 : 0 ≤ B := (w.nonneg 0).trans (hB 0)
  set KΦ := ∫ y, ‖phiLine w ε y‖
  have hKΦ : 0 ≤ KΦ := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨1 / (2 * Real.pi) * KΦ * (Kr * (Kκ * B * (3 / 2 * K₃))), by positivity,
    fun Q T N Y D k α hk hT hQ hN hY hYQ hD0 hD ↦ ?_⟩
  have hY0 : 0 ≤ Y := by linarith
  set Hb := Kr * (Y * k) ^ (3 * ε) *
    (Kκ * Q ^ ε * Y ^ (2 * ε) * B * (3 / 2 * D * (K₃ * ((k : ℝ) * N) ^ (3 * ε) *
      ∑ u ∈ pairs N, ‖α u‖ ^ 2)))
  have hH : ∀ y, ‖shiftH w Q T N Y ε k α y‖ ≤ Hb := by
    intro y
    have hre : ε ≤ ((ε : ℂ) + y * Complex.I).re := by simp
    have h := norm_shiftH_le w (K := Kκ * Q ^ ε * Y ^ (2 * ε))
      (K₃ := K₃ * ((k : ℝ) * N) ^ (3 * ε)) hT hB hk hε hYQ hD0 α y
      (fun r c ↦ hκ Q Y k r y c hQ hY0) hD
      (by
        have := h₃ α k (by omega) N _ hre
        refine this.trans (le_of_eq ?_)
        ring)
    refine h.trans ?_
    rw [← sum_mul]
    have hc : 0 ≤ Kκ * Q ^ ε * Y ^ (2 * ε) * B * (3 / 2 * D * (K₃ * ((k : ℝ) * N) ^ (3 * ε) *
        ∑ u ∈ pairs N, ‖α u‖ ^ 2)) := by
      have h1 : 0 ≤ Y ^ (2 * ε) := Real.rpow_nonneg hY0 _
      have h2 : 0 ≤ ((k : ℝ) * N) ^ (3 * ε) := Real.rpow_nonneg (by positivity) _
      have h3 : 0 ≤ ∑ u ∈ pairs N, ‖α u‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
      have h4 : 0 ≤ Q ^ ε := Real.rpow_nonneg hQ.le _
      have h5 : 0 ≤ K₃ * ((k : ℝ) * N) ^ (3 * ε) * ∑ u ∈ pairs N, ‖α u‖ ^ 2 :=
        mul_nonneg (mul_nonneg hK₃.le h2) h3
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hKκ h4) h1) hB0)
        (mul_nonneg (mul_nonneg (by norm_num) hD0) h5)
    calc (∑ r ∈ moduliW Q, if (r : ℝ) ≤ Y ∧ ∀ p, p.Prime → p ∣ r → p ∣ k then
          ((r * k : ℕ) : ℝ) / ((r * k).totient : ℝ) * (Nat.clog 2 ⌊Y / r⌋₊ + 1 : ℕ) else 0) *
          (Kκ * Q ^ ε * Y ^ (2 * ε) * B * (3 / 2 * D * (K₃ * ((k : ℝ) * N) ^ (3 * ε) *
            ∑ u ∈ pairs N, ‖α u‖ ^ 2)))
        ≤ Kr * (Y * k) ^ (3 * ε) * (Kκ * Q ^ ε * Y ^ (2 * ε) * B * (3 / 2 * D *
            (K₃ * ((k : ℝ) * N) ^ (3 * ε) * ∑ u ∈ pairs N, ‖α u‖ ^ 2))) :=
          mul_le_mul_of_nonneg_right (hr Q Y k hk hY) hc
      _ = Hb := rfl
  rw [smallShift_eq w hk hQ hε hε1 α, norm_mul]
  have hI : ‖∫ y, phiLine w ε y * shiftH w Q T N Y ε k α y‖ ≤ KΦ * Hb := by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ((integrable_phiLine w hε hε1).norm.mul_const Hb)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hH y) (norm_nonneg _)
  have h2π : ‖(1 : ℂ) / (2 * Real.pi)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Complex.norm_two, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [h2π]
  calc 1 / (2 * Real.pi) * ‖∫ y, phiLine w ε y * shiftH w Q T N Y ε k α y‖
      ≤ 1 / (2 * Real.pi) * (KΦ * Hb) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by simp only [Hb]; ring
