-- Prove2me | solution 1 for Young.Hybrid.norm_piece_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:08:28.18568+00:00
-- url     : https://prove2.me/submissions/1bd8d48e-ac07-4ff3-ae51-7a2200cf0849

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
import Theorems.hex_4f.hex_f8.Thm_Young_Hybrid_coprime_mul_of_smooth
import Theorems.hex_fd.hex_99.Thm_Young_Hybrid_norm_family_le
import Theorems.hex_c7.hex_15.Thm_Young_Hybrid_sum_allPrim_dyadic
import Theorems.hex_45.hex_7f.Thm_Young_Hybrid_two_pow_clog_le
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











open scoped Classical in
theorem kappa_ne_zero {Q Y ε : ℝ} {k r : ℕ} {y : ℝ} {c : ℕ} (h : kappa Q Y ε k r y c ≠ 0) :
    ((c * r : ℕ) : ℝ) ≤ Y ∧ Nat.Coprime c k := by
  unfold kappa at h
  by_contra h'
  exact h (if_neg h')

theorem le_floor_div_of_mul_le {c r : ℕ} {Y : ℝ} (hr : 1 ≤ r) (h : ((c * r : ℕ) : ℝ) ≤ Y) :
    c ≤ ⌊Y / r⌋₊ := by
  refine Nat.le_floor ?_
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [le_div_iff₀ hr']
  exact_mod_cast h

















end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- **The `(r, S)`-piece**: with `Δ`-bounds `D` at `(2^j, rk, U, N)` for the dyadic heights
`U ∈ {T/2, T, 2T}` and `2^j ≤ 2Y/r`, and `|κ_r| ≤ K`,
`φ(rk) |Σ_χ κ_r(c) B_{r,S}(χ)| ≤ L K B_w (3/2) D Σ (|A^S|² + |A'^S|²)` with
`L = ⌈log₂ ⌊Y/r⌋⌉ + 1`. -/
theorem solution (w : YWeight) {Q T N Y ε B D K : ℝ} {k r : ℕ} (hT : 0 < T)
    (hB : ∀ x, w.w x ≤ B) (hk : 1 ≤ k) (hr : 1 ≤ r) (hrY : (r : ℝ) ≤ Y) (hYQ : Y ≤ 2 * Q)
    (hsm : ∀ p, p.Prime → p ∣ r → p ∣ k) (α : ℕ × ℕ → ℂ) (S : Finset ℕ) (y : ℝ)
    (hκ : ∀ c, ‖kappa Q Y ε k r y c‖ ≤ K)
    (hD : ∀ j : ℕ, (2 : ℝ) ^ j ≤ 2 * Y / r → ∀ U : ℝ, (U = T / 2 ∨ U = T ∨ U = 2 * T) →
      YoungBound allΘ (2 ^ j) (r * k) U N D) :
    ((r * k).totient : ℝ) * ‖∑ x ∈ allPrim ⌊2 * Q⌋₊,
        kappa Q Y ε k r y x.1 * sepForm w T N ε k r α S y x‖ ≤
      (Nat.clog 2 ⌊Y / r⌋₊ + 1 : ℕ) * (K * B * (3 / 2 * D *
        ∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
          ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2))) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hM1 : 1 ≤ ⌊Y / r⌋₊ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hr0]; linarith)
  have hMB : ⌊Y / r⌋₊ ≤ ⌊2 * Q⌋₊ := Nat.floor_mono (by
    rw [div_le_iff₀ hr0]
    nlinarith [show (1 : ℝ) ≤ r by exact_mod_cast hr, show (0 : ℝ) ≤ Y by linarith])
  rw [sum_allPrim_dyadic (ℓ := r * k) hMB _ fun x hx ↦ by
    have h := kappa_ne_zero (left_ne_zero_of_mul hx)
    exact ⟨le_floor_div_of_mul_le hr h.1, coprime_mul_of_smooth h.2 hsm⟩]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun j hj ↦ ?_).trans (le_of_eq (by rw [sum_const, card_range, nsmul_eq_mul]))
  have hj2 : (2 : ℝ) ^ j ≤ 2 * Y / r := by
    have h1 : (2 : ℝ) ^ j ≤ 2 ^ (Nat.clog 2 ⌊Y / r⌋₊) :=
      pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 (mem_range.1 hj))
    have h2 := two_pow_clog_le hM1
    have h3 : (⌊Y / r⌋₊ : ℝ) ≤ Y / r := Nat.floor_le (div_nonneg (by linarith) hr0.le)
    rw [mul_div_assoc]
    linarith
  have hℓ : 1 ≤ r * k := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h := norm_family_le w hT hB hℓ (2 ^ j) N (kappa Q Y ε k r y) hκ
    (sepCoeff α k S (ε + y * Complex.I)) (sepCoeff' α k S (ε + y * Complex.I))
  refine h.trans ?_
  have hK : 0 ≤ K := (norm_nonneg _).trans (hκ 0)
  have hB0 : 0 ≤ B := (w.nonneg 0).trans (hB 0)
  have hb : ∀ U, (U = T / 2 ∨ U = T ∨ U = 2 * T) →
      (youngSum allΘ (2 ^ j) (r * k) U N (sepCoeff α k S (ε + y * Complex.I)) +
        youngSum allΘ (2 ^ j) (r * k) U N (sepCoeff' α k S (ε + y * Complex.I))) / 2 ≤
      D * (∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
          ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2)) / 2 := by
    intro U hU
    have h1 := hD j hj2 U hU (sepCoeff α k S (ε + y * Complex.I))
    have h2 := hD j hj2 U hU (sepCoeff' α k S (ε + y * Complex.I))
    rw [sum_add_distrib, mul_add]
    linarith
  have := add_le_add (add_le_add (hb (T / 2) (Or.inl rfl)) (hb T (Or.inr (Or.inl rfl))))
    (hb (2 * T) (Or.inr (Or.inr rfl)))
  calc K * B * ((youngSum allΘ (2 ^ j) (r * k) (T / 2) N (sepCoeff α k S (↑ε + ↑y * Complex.I)) +
            youngSum allΘ (2 ^ j) (r * k) (T / 2) N (sepCoeff' α k S (↑ε + ↑y * Complex.I))) / 2 +
          (youngSum allΘ (2 ^ j) (r * k) T N (sepCoeff α k S (↑ε + ↑y * Complex.I)) +
              youngSum allΘ (2 ^ j) (r * k) T N (sepCoeff' α k S (↑ε + ↑y * Complex.I))) / 2 +
          (youngSum allΘ (2 ^ j) (r * k) (2 * T) N (sepCoeff α k S (↑ε + ↑y * Complex.I)) +
              youngSum allΘ (2 ^ j) (r * k) (2 * T) N (sepCoeff' α k S (↑ε + ↑y * Complex.I))) / 2)
      ≤ K * B * (D * (∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
          ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2)) / 2 +
        D * (∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
          ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2)) / 2 +
        D * (∑ u ∈ pairs N, (‖sepCoeff α k S (ε + y * Complex.I) u‖ ^ 2 +
          ‖sepCoeff' α k S (ε + y * Complex.I) u‖ ^ 2)) / 2) :=
        mul_le_mul_of_nonneg_left this (mul_nonneg hK hB0)
    _ = _ := by ring
