-- Prove2me | solution 1 for LindelofHypothesis.second_moment_asymptotic
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-27T15:57:40.328693+00:00
-- url     : https://prove2.me/submissions/8fa17f64-82c8-46b3-b515-0d887ce2a3b2

import Mathlib
import Theorems.hex_63.hex_53.Thm_RSSeam_rs_Z_C0_seam
import Definitions.hex_94.hex_66.Def_ArdaRH65K_RS_B3

-- vendored from Solutions.Lib.SecondMoment
section Solutions_Lib_SecondMoment

/-!
Shared definitions for the second moment of ζ on the critical line (Littlewood), built on the
Riemann–Siegel formula `RSSeam.rs_Z_C0_seam`. With `N(t) = RSInt.rsNn t = ⌊√(t/2π)⌋` and
`θ(t) = RSInt.rsThetaMain t = (t/2) log(t/2π) − t/2 − π/8`:

* `Fz t = 2 Σ_{n ≤ N(t)} n^{-1/2} cos(θ(t) − t log n)`, the Riemann–Siegel main sum;
* `Dz t = Σ_{n ≤ N(t)} 1/n`, the diagonal;
* `Gz t = Σ_{m,n ≤ N(t)} (mn)^{-1/2} cos(t (log m − log n))`, diagonal included;
* `Xz t = Σ_{m,n ≤ N(t)} (mn)^{-1/2} cos(2θ(t) − t (log m + log n))`.

`Fz_sq` gives `Fz² = 2 Gz + 2 Xz`. `le_rsNn_iff` and `sum_Icc_rsNn` turn the moving cut `n ≤ N(t)`
into the indicator `2πn² ≤ t` over a fixed range, which is how sums and integrals are swapped.
-/

open Real Finset

namespace P2mLib.SecondMoment

/-- The Riemann–Siegel main sum `2 Σ_{n ≤ N(t)} n^{-1/2} cos(θ(t) − t log n)`. -/
noncomputable def Fz (t : ℝ) : ℝ :=
  2 * ∑ n ∈ Icc 1 (RSInt.rsNn t), (n : ℝ) ^ (-(1 / 2 : ℝ)) *
    Real.cos (RSInt.rsThetaMain t - t * Real.log n)

/-- The diagonal `Σ_{n ≤ N(t)} 1/n`. -/
noncomputable def Dz (t : ℝ) : ℝ := ∑ n ∈ Icc 1 (RSInt.rsNn t), 1 / (n : ℝ)

/-- `Σ_{m,n ≤ N(t)} (mn)^{-1/2} cos(t (log m − log n))`, diagonal included. -/
noncomputable def Gz (t : ℝ) : ℝ :=
  ∑ m ∈ Icc 1 (RSInt.rsNn t), ∑ n ∈ Icc 1 (RSInt.rsNn t),
    (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * (Real.log m - Real.log n))

/-- `Σ_{m,n ≤ N(t)} (mn)^{-1/2} cos(2θ(t) − t (log m + log n))`. -/
noncomputable def Xz (t : ℝ) : ℝ :=
  ∑ m ∈ Icc 1 (RSInt.rsNn t), ∑ n ∈ Icc 1 (RSInt.rsNn t),
    (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.cos (2 * RSInt.rsThetaMain t - t * (Real.log m + Real.log n))

/-- `n ≤ N(t)` exactly when `2πn² ≤ t`. -/
lemma le_rsNn_iff (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : n ≤ RSInt.rsNn t ↔ 2 * π * (n : ℝ) ^ 2 ≤ t := by
  unfold RSInt.rsNn RSInt.rsAlpha
  rw [Nat.le_floor_iff (Real.sqrt_nonneg _), Real.le_sqrt (Nat.cast_nonneg n) (by positivity),
    le_div_iff₀ (by positivity), mul_comm]

lemma rsNn_mono {s t : ℝ} (hst : s ≤ t) : RSInt.rsNn s ≤ RSInt.rsNn t := by
  unfold RSInt.rsNn RSInt.rsAlpha
  exact Nat.floor_le_floor (Real.sqrt_le_sqrt (by gcongr))

lemma rsNn_le_sqrt {t : ℝ} (ht : 0 ≤ t) : (RSInt.rsNn t : ℝ) ≤ Real.sqrt (t / (2 * π)) := by
  unfold RSInt.rsNn RSInt.rsAlpha
  exact Nat.floor_le (Real.sqrt_nonneg _)

/-- For `0 ≤ t ≤ T`, the sum up to `N(t)` is the sum up to `N(T)` with the indicator `2πn² ≤ t`. -/
lemma sum_Icc_rsNn {M : Type*} [AddCommMonoid M] (f : ℕ → M) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    ∑ n ∈ Icc 1 (RSInt.rsNn t), f n =
      ∑ n ∈ Icc 1 (RSInt.rsNn T), if 2 * π * (n : ℝ) ^ 2 ≤ t then f n else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_Icc, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2.trans (rsNn_mono htT)⟩, (le_rsNn_iff n ht).1 h2⟩
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, (le_rsNn_iff n ht).2 h3⟩

/-- `Fz² = 2 Gz + 2 Xz` (product-to-sum). -/
lemma Fz_sq (t : ℝ) : Fz t ^ 2 = 2 * Gz t + 2 * Xz t := by
  unfold Fz Gz Xz
  have h4 : ∀ x : ℝ, (2 * x) ^ 2 = 4 * (x * x) := fun x => by ring
  rw [h4, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 : Real.cos (RSInt.rsThetaMain t - t * Real.log m) *
      Real.cos (RSInt.rsThetaMain t - t * Real.log n) =
      (Real.cos (t * (Real.log m - Real.log n)) +
        Real.cos (2 * RSInt.rsThetaMain t - t * (Real.log m + Real.log n))) / 2 := by
    rw [Real.cos_add_cos]
    have e1 : (t * (Real.log m - Real.log n) +
        (2 * RSInt.rsThetaMain t - t * (Real.log m + Real.log n))) / 2 =
        RSInt.rsThetaMain t - t * Real.log n := by ring
    have e2 : (t * (Real.log m - Real.log n) -
        (2 * RSInt.rsThetaMain t - t * (Real.log m + Real.log n))) / 2 =
        -(RSInt.rsThetaMain t - t * Real.log m) := by ring
    rw [e1, e2, Real.cos_neg]; ring
  linear_combination (4 * ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)))) * h1

end P2mLib.SecondMoment

end Solutions_Lib_SecondMoment

/-!
# Littlewood's second moment: `∫₀ᵀ |ζ(1/2+it)|² dt = T log T + cT + o(T)`

Route (all from the Riemann–Siegel formula `RSSeam.rs_Z_C0_seam`):
* `rs_approx`: off a countable set, `|ζ(1/2+it)| = |R|` with `|R − F(t)| ≤ 9 t^{-1/4}`, where
  `F = Fz` is the Riemann–Siegel main sum; hence `pointwise_sq`.
* `Fz_sq` (Lib): `F² = 2G + 2X`; `G − D` (off-diagonal) and `X` integrate to `O(√T log T)`
  (`sm_oscillatory`); the diagonal `D = Σ_{n ≤ N(t)} 1/n` integrates to `T/2 log T + κT + o(T)`
  (`sm_diagonal`).
* The error `|F| t^{-1/4}` is absorbed by AM-GM with weight `T^{-1/4}`.

The Ψ-bound, conjugation and countable-bad-set lemmas are taken from the accepted proof of
`LindelofHypothesis.moment_bound_of_k_le_two`.
-/

-- p2m: merged-from Sol_SM_oscillatory.lean

namespace SMOsc

open P2mLib.SecondMoment MeasureTheory Real Finset

/-- First-derivative test: if `φ' ≥ λ > 0` on `[a, b]` and `φ'' ≥ 0`, then `|∫ cos φ| ≤ 2/λ`. -/
lemma fdt {φ φ' φ'' : ℝ → ℝ} {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.Icc a b, HasDerivAt φ' (φ'' x) x)
    (hc : ContinuousOn φ'' (Set.Icc a b))
    (h0 : ∀ x ∈ Set.Icc a b, 0 ≤ φ'' x)
    (hl : ∀ x ∈ Set.Icc a b, lam ≤ φ' x) :
    |∫ x in a..b, Real.cos (φ x)| ≤ 2 / lam := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hpos : ∀ x ∈ Set.Icc a b, 0 < φ' x := fun x hx => hlam.trans_le (hl x hx)
  set u : ℝ → ℝ := fun x => (φ' x)⁻¹ with hu_def
  set u' : ℝ → ℝ := fun x => -(φ'' x) / φ' x ^ 2 with hu'_def
  have hu : ∀ x ∈ Set.uIcc a b, HasDerivAt u (u' x) x := by
    intro x hx; rw [huIcc] at hx
    have := (hasDerivAt_inv (hpos x hx).ne').comp x (hφ' x hx)
    refine this.congr_deriv ?_
    simp only [hu'_def]; field_simp
  have hv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun x => Real.sin (φ x)) (Real.cos (φ x) * φ' x) x := by
    intro x hx; rw [huIcc] at hx
    exact (hφ x hx).sin
  have hφ'c : ContinuousOn φ' (Set.Icc a b) := fun x hx =>
    (hφ' x hx).continuousAt.continuousWithinAt
  have hφc : ContinuousOn φ (Set.Icc a b) := fun x hx =>
    (hφ x hx).continuousAt.continuousWithinAt
  have hu'i : IntervalIntegrable u' volume a b := by
    apply ContinuousOn.intervalIntegrable; rw [huIcc]
    exact (hc.neg).div (hφ'c.pow 2) fun x hx => pow_ne_zero 2 (hpos x hx).ne'
  have hv'i : IntervalIntegrable (fun x => Real.cos (φ x) * φ' x) volume a b := by
    apply ContinuousOn.intervalIntegrable; rw [huIcc]
    exact (Real.continuous_cos.comp_continuousOn hφc).mul hφ'c
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'i hv'i
  have hcongr : ∫ x in a..b, Real.cos (φ x) =
      ∫ x in a..b, u x * (Real.cos (φ x) * φ' x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [huIcc] at hx
    simp only [hu_def]
    field_simp [(hpos x hx).ne']
  have hftc : ∫ x in a..b, u' x = u b - u a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hu hu'i
  have hu'n : ∀ x ∈ Set.Icc a b, u' x ≤ 0 := by
    intro x hx; simp only [hu'_def]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (h0 x hx)) (sq_nonneg _)
  have hI : |∫ x in a..b, u' x * Real.sin (φ x)| ≤ u a - u b := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    have hm : ∫ x in a..b, |u' x * Real.sin (φ x)| ≤ ∫ x in a..b, -u' x := by
      refine intervalIntegral.integral_mono_on hab ?_ hu'i.neg ?_
      · apply ContinuousOn.intervalIntegrable; rw [huIcc]
        refine (ContinuousOn.mul ?_ (Real.continuous_sin.comp_continuousOn hφc)).abs
        exact (hc.neg).div (hφ'c.pow 2) fun x hx => pow_ne_zero 2 (hpos x hx).ne'
      · intro x hx
        rw [abs_mul, abs_of_nonpos (hu'n x hx)]
        nlinarith [Real.abs_sin_le_one (φ x), hu'n x hx]
    rw [intervalIntegral.integral_neg, hftc] at hm
    linarith
  have hua : 0 < u a := inv_pos.2 (hpos a ⟨le_rfl, hab⟩)
  have hub : 0 < u b := inv_pos.2 (hpos b ⟨hab, le_rfl⟩)
  have hua' : u a ≤ 1 / lam := by
    simp only [hu_def, one_div]
    exact inv_anti₀ hlam (hl a ⟨le_rfl, hab⟩)
  rw [hcongr, hibp]
  have h1 : |u b * Real.sin (φ b)| ≤ u b := by
    rw [abs_mul, abs_of_pos hub]; nlinarith [Real.abs_sin_le_one (φ b)]
  have h2 : |u a * Real.sin (φ a)| ≤ u a := by
    rw [abs_mul, abs_of_pos hua]; nlinarith [Real.abs_sin_le_one (φ a)]
  calc _ ≤ |u b * Real.sin (φ b)| + |u a * Real.sin (φ a)| +
        |∫ x in a..b, u' x * Real.sin (φ x)| := by
          have := abs_sub (u b * Real.sin (φ b) - u a * Real.sin (φ a))
            (∫ x in a..b, u' x * Real.sin (φ x))
          have := abs_sub (u b * Real.sin (φ b)) (u a * Real.sin (φ a))
          linarith
    _ ≤ 2 * u a := by linarith
    _ ≤ 2 / lam := by rw [show 2 / lam = 2 * (1 / lam) by ring]; linarith

/-- `t ↦ [τ ≤ t] g t` is interval integrable on every interval. -/
lemma ind_ii {g : ℝ → ℝ} (hg : Continuous g) (τ a b : ℝ) :
    IntervalIntegrable (fun t => if τ ≤ t then g t else 0) volume a b := by
  have hf : (fun t => if τ ≤ t then g t else 0) = Set.indicator (Set.Ici τ) g := by
    ext t; simp [Set.indicator]
  rw [hf, intervalIntegrable_iff]
  exact ((hg.intervalIntegrable a b).def'.indicator measurableSet_Ici)

/-- Integrating `[τ ≤ t] g t` over `[a, T]` integrates `g` over `[max a τ, T]`. -/
lemma ind_integral {g : ℝ → ℝ} (hg : Continuous g) {a T τ : ℝ} (haT : a ≤ T) (hτ : τ ≤ T) :
    ∫ t in a..T, (if τ ≤ t then g t else 0) = ∫ t in (max a τ)..T, g t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := max a τ) (ind_ii hg τ _ _)
    (ind_ii hg τ _ _)]
  have h1 : ∫ t in a..max a τ, (if τ ≤ t then g t else 0) = 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := max a τ) (μ := volume) (E := ℝ)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(Set.countable_singleton τ).ae_notMem volume] with x hx hxI
    rw [Set.uIoc_of_le (le_max_left _ _)] at hxI
    have hxτ : x ≠ τ := hx
    have : x < τ := by
      rcases le_total a τ with h | h
      · rw [max_eq_right h] at hxI; exact lt_of_le_of_ne hxI.2 hxτ
      · rw [max_eq_left h] at hxI; exact absurd hxI.2 (not_le.2 hxI.1)
    simp [not_le.2 this]
  have h2 : ∫ t in max a τ..T, (if τ ≤ t then g t else 0) = ∫ t in (max a τ)..T, g t := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (max_le haT hτ)] at hx
    simp [(le_max_right a τ).trans hx.1]
  rw [h1, h2, zero_add]

/-- A double sum over `m, n ≤ N(t)`. -/
noncomputable def S (g : ℕ → ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ m ∈ Icc 1 (RSInt.rsNn t), ∑ n ∈ Icc 1 (RSInt.rsNn t), g m n t

/-- The time from which the pair `(m, n)` is present: `2π max(m, n)²`. -/
noncomputable def τ (m n : ℕ) : ℝ := max (2 * π * (m : ℝ) ^ 2) (2 * π * (n : ℝ) ^ 2)

lemma S_eq (g : ℕ → ℕ → ℝ → ℝ) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    S g t = ∑ m ∈ Icc 1 (RSInt.rsNn T), ∑ n ∈ Icc 1 (RSInt.rsNn T),
      if τ m n ≤ t then g m n t else 0 := by
  unfold S
  rw [sum_Icc_rsNn _ ht htT]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [sum_Icc_rsNn _ ht htT]
  by_cases hm : 2 * π * (m : ℝ) ^ 2 ≤ t
  · simp only [hm, if_true, τ, max_le_iff, true_and]
  · simp [hm, τ]

lemma τ_le {m n : ℕ} {T : ℝ} (hT : 0 ≤ T) (hm : m ∈ Icc 1 (RSInt.rsNn T))
    (hn : n ∈ Icc 1 (RSInt.rsNn T)) : τ m n ≤ T :=
  max_le ((le_rsNn_iff m hT).1 (Finset.mem_Icc.1 hm).2) ((le_rsNn_iff n hT).1 (Finset.mem_Icc.1 hn).2)

lemma ii_sum {s : Finset ℕ} {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  have := IntervalIntegrable.sum s h
  rwa [Finset.sum_fn] at this

lemma F_ii (g : ℕ → ℕ → ℝ → ℝ) (hg : ∀ m n, Continuous (g m n)) (s : Finset ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t => ∑ m ∈ s, ∑ n ∈ s, if τ m n ≤ t then g m n t else 0)
      volume a b :=
  ii_sum fun m _ => ii_sum fun n _ => ind_ii (hg m n) _ _ _

lemma S_ii (g : ℕ → ℕ → ℝ → ℝ) (hg : ∀ m n, Continuous (g m n)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : IntervalIntegrable (S g) volume a b := by
  have hF := F_ii g hg (Icc 1 (RSInt.rsNn (max a b))) a b
  rw [intervalIntegrable_iff] at hF ⊢
  refine hF.congr_fun (fun t ht => ?_) measurableSet_uIoc
  rw [Set.uIoc] at ht
  exact (S_eq g (le_trans (le_min ha hb) ht.1.le) ht.2).symm

lemma S_bound (g : ℕ → ℕ → ℝ → ℝ) (hg : ∀ m n, Continuous (g m n)) (B : ℕ → ℕ → ℝ)
    {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T)
    (hB : ∀ m ∈ Icc 1 (RSInt.rsNn T), ∀ n ∈ Icc 1 (RSInt.rsNn T), ∀ c, τ m n ≤ c → c ≤ T →
      |∫ t in c..T, g m n t| ≤ B m n) :
    |∫ t in a..T, S g t| ≤ ∑ m ∈ Icc 1 (RSInt.rsNn T), ∑ n ∈ Icc 1 (RSInt.rsNn T), B m n := by
  have hT : 0 ≤ T := ha.trans haT
  rw [intervalIntegral.integral_congr (g := fun t => ∑ m ∈ Icc 1 (RSInt.rsNn T),
      ∑ n ∈ Icc 1 (RSInt.rsNn T), if τ m n ≤ t then g m n t else 0) fun t ht => by
    rw [Set.uIcc_of_le haT] at ht
    exact S_eq g (ha.trans ht.1) ht.2]
  rw [intervalIntegral.integral_finsetSum fun m _ => ii_sum fun n _ => ind_ii (hg m n) _ _ _]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [intervalIntegral.integral_finsetSum fun n _ => ind_ii (hg m n) _ _ _]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [ind_integral (hg m n) haT (τ_le hT hm hn)]
  exact hB m hm n hn _ (le_max_right _ _) (max_le haT (τ_le hT hm hn))

lemma w_eq (m n : ℕ) : (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
    (Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹ := by
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _),
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

lemma pair_ineq_lt {m n : ℝ} (hm : 1 ≤ m) (hmn : m < n) :
    (Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹ / |Real.log m - Real.log n| ≤ 2 / (n - m) + 1 / m := by
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have hlog : (n - m) / n ≤ Real.log n - Real.log m := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hn0 hm0)
    rw [Real.log_div hn0.ne' hm0.ne', inv_div] at this
    have e : (n - m) / n = 1 - m / n := by field_simp
    linarith
  have hd : 0 < (n - m) / n := div_pos (by linarith) hn0
  rw [abs_sub_comm, abs_of_pos (hd.trans_le hlog)]
  set s := Real.sqrt m with hs
  set r := Real.sqrt n with hr
  have hs0 : 0 < s := Real.sqrt_pos.2 hm0
  have hr0 : 0 < r := Real.sqrt_pos.2 hn0
  have hms : m = s ^ 2 := (Real.sq_sqrt hm0.le).symm
  have hnr : n = r ^ 2 := (Real.sq_sqrt hn0.le).symm
  calc s⁻¹ * r⁻¹ / (Real.log n - Real.log m) ≤ s⁻¹ * r⁻¹ / ((n - m) / n) :=
        div_le_div_of_nonneg_left (by positivity) hd hlog
    _ ≤ 2 / (n - m) + 1 / m := by
        have hsr : s < r := by rw [hs, hr]; exact Real.sqrt_lt_sqrt hm0.le hmn
        have hnm : 0 < n - m := by linarith
        rw [hms, hnr] at hnm ⊢
        rw [div_add_div _ _ hnm.ne' (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        field_simp
        nlinarith [mul_pos hs0 hr0, sq_nonneg (r - s), mul_pos (mul_pos hs0 hr0) hnm]

lemma pair_ineq {m n : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) :
    (Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹ / |Real.log m - Real.log n| ≤
      2 / |n - m| + 1 / m + 1 / n := by
  have hm' : 0 ≤ 1 / m := by positivity
  have hn' : 0 ≤ 1 / n := by positivity
  rcases lt_or_gt_of_ne hne with h | h
  · have := pair_ineq_lt hm h
    rw [abs_of_pos (by linarith : 0 < n - m)]; linarith
  · have := pair_ineq_lt hn h
    rw [mul_comm, abs_sub_comm, abs_sub_comm n m, abs_of_pos (by linarith : 0 < m - n)]
    linarith

/-- `H_N = Σ_{k ≤ N} 1/k`. -/
noncomputable def H (N : ℕ) : ℝ := ∑ k ∈ Icc 1 N, 1 / (k : ℝ)

lemma H_le (N : ℕ) : H N ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [H] using h

lemma H_nonneg (N : ℕ) : 0 ≤ H N := Finset.sum_nonneg fun _ _ => by positivity

lemma reflect_sum (N : ℕ) (s : Finset ℕ) (g : ℕ → ℕ) (hinj : Set.InjOn g s)
    (hmaps : ∀ n ∈ s, g n ∈ Icc 1 N) : ∑ n ∈ s, 1 / ((g n : ℕ) : ℝ) ≤ H N := by
  classical
  rw [← Finset.sum_image (f := fun k : ℕ => 1 / (k : ℝ)) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
  intro k hk
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hk
  exact hmaps n hn

lemma dist_sum (N m : ℕ) (hmN : m ≤ N) :
    ∑ n ∈ Icc 1 N, (if m = n then 0 else 1 / |(n : ℝ) - m|) ≤ 2 * H N := by
  have hsplit : ∀ n ∈ Icc 1 N, (if m = n then 0 else 1 / |(n : ℝ) - m|) =
      (if n < m then 1 / ((m - n : ℕ) : ℝ) else 0) +
        (if m < n then 1 / ((n - m : ℕ) : ℝ) else 0) := by
    intro n _
    rcases lt_trichotomy n m with h | h | h
    · have hc : (n : ℝ) < m := by exact_mod_cast h
      rw [if_neg (by omega), if_pos h, if_neg (by omega), Nat.cast_sub h.le,
        abs_of_neg (by linarith), neg_sub, add_zero]
    · subst h; simp
    · have hc : (m : ℝ) < n := by exact_mod_cast h
      rw [if_neg (by omega), if_neg (by omega), if_pos h, Nat.cast_sub h.le,
        abs_of_pos (by linarith), zero_add]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, two_mul]
  gcongr
  · refine reflect_sum N _ (fun n => m - n) ?_ ?_
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hx hy
      simp only at hxy; omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
  · refine reflect_sum N _ (fun n => n - m) ?_ ?_
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hx hy
      simp only at hxy; omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega

/-- Per-pair bound used for both `Gz − Dz` and `Xz`. -/
noncomputable def B (m n : ℕ) : ℝ :=
  if m = n then 15 else 2 * (2 / |(n : ℝ) - m| + 1 / m + 1 / n)

lemma B_sum (N : ℕ) :
    ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, B m n ≤ 27 * N * (1 + Real.log N) := by
  have hrow : ∀ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, B m n ≤ 15 + 8 * H N + N * (2 / m) + 2 * H N := by
    intro m hm
    calc ∑ n ∈ Icc 1 N, B m n ≤ ∑ n ∈ Icc 1 N, ((if m = n then 15 else 0) +
          4 * (if m = n then 0 else 1 / |(n : ℝ) - m|) + 2 / (m : ℝ) + 2 * (1 / (n : ℝ))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          unfold B
          split_ifs with h
          · subst h
            have : (0 : ℝ) ≤ 2 / (m : ℝ) := by positivity
            have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
            linarith
          · apply le_of_eq; ring
      _ = 15 + 4 * ∑ n ∈ Icc 1 N, (if m = n then 0 else 1 / |(n : ℝ) - m|) + N * (2 / m) +
          2 * H N := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_ite_eq, if_pos hm, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
            Nat.card_Icc, H]
          simp
      _ ≤ 15 + 8 * H N + N * (2 / m) + 2 * H N := by
          have := dist_sum N m (Finset.mem_Icc.1 hm).2; linarith
  have hN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  calc ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, B m n
      ≤ ∑ m ∈ Icc 1 N, (15 + 8 * H N + N * (2 / m) + 2 * H N) := Finset.sum_le_sum hrow
    _ = 15 * N + 12 * N * H N := by
        have h2 : ∑ m ∈ Icc 1 N, (N : ℝ) * (2 / m) = 2 * N * H N := by
          rw [H, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, h2]
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        ring
    _ ≤ 27 * N * (1 + Real.log N) := by
        have := H_le N
        have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith

/-- The weight `(mn)^{-1/2}`. -/
noncomputable def w (m n : ℕ) : ℝ := (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))

lemma w_nonneg (m n : ℕ) : 0 ≤ w m n := by unfold w; positivity

lemma w_diag (n : ℕ) : w n n = 1 / n := by
  rw [w, w_eq, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), one_div]

/-- Weighted off-diagonal step: a `2/|log m − log n|` bound on `∫ cos` gives `B m n`. -/
lemma weighted {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) {c T : ℝ} {f : ℝ → ℝ}
    (hf : |∫ x in c..T, Real.cos (f x)| ≤ 2 / |Real.log m - Real.log n|) :
    |∫ x in c..T, w m n * Real.cos (f x)| ≤ B m n := by
  rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (w_nonneg m n), B, if_neg hne]
  have hp := pair_ineq (m := (m : ℝ)) (n := (n : ℝ)) (by exact_mod_cast hm) (by exact_mod_cast hn)
    (by exact_mod_cast hne)
  have hw : w m n = (Real.sqrt m)⁻¹ * (Real.sqrt n)⁻¹ := w_eq m n
  rw [← hw] at hp
  have hlam : 0 < |Real.log m - Real.log n| := by
    refine abs_pos.2 (sub_ne_zero.2 fun h => hne ?_)
    have := Real.log_injOn_pos (Set.mem_Ioi.2 (by exact_mod_cast hm : (0 : ℝ) < m))
      (Set.mem_Ioi.2 (by exact_mod_cast hn : (0 : ℝ) < n)) h
    exact_mod_cast this
  calc w m n * |∫ x in c..T, Real.cos (f x)| ≤ w m n * (2 / |Real.log m - Real.log n|) :=
        mul_le_mul_of_nonneg_left hf (w_nonneg m n)
    _ = 2 * (w m n / |Real.log m - Real.log n|) := by ring
    _ ≤ 2 * (2 / |(n : ℝ) - m| + 1 / m + 1 / n) := by linarith

lemma cos_mul_abs (t l : ℝ) : Real.cos (t * l) = Real.cos (t * |l|) := by
  rcases abs_choice l with h | h <;> rw [h]
  rw [mul_neg, Real.cos_neg]

/-- The off-diagonal integrand of `Gz − Dz`. -/
noncomputable def gO (m n : ℕ) (t : ℝ) : ℝ :=
  if m = n then 0 else w m n * Real.cos (t * (Real.log m - Real.log n))

lemma gO_cont (m n : ℕ) : Continuous (gO m n) := by
  unfold gO; by_cases h : m = n <;> simp only [h, if_true, if_false] <;> fun_prop

lemma gO_bound {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {c T : ℝ} (hcT : c ≤ T) :
    |∫ t in c..T, gO m n t| ≤ B m n := by
  by_cases hne : m = n
  · simp [gO, hne, B]
  simp only [gO, if_neg hne]
  simp_rw [cos_mul_abs _ (Real.log m - Real.log n)]
  refine weighted hm hn hne ?_
  have hlam : 0 < |Real.log m - Real.log n| := by
    refine abs_pos.2 (sub_ne_zero.2 fun h => hne ?_)
    have := Real.log_injOn_pos (Set.mem_Ioi.2 (by exact_mod_cast hm : (0 : ℝ) < m))
      (Set.mem_Ioi.2 (by exact_mod_cast hn : (0 : ℝ) < n)) h
    exact_mod_cast this
  refine fdt (φ' := fun _ => |Real.log m - Real.log n|) (φ'' := fun _ => 0) hcT hlam
    (fun x _ => hasDerivAt_mul_const _) (fun x _ => hasDerivAt_const _ _) continuousOn_const
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)

/-- The phase `2θ(t) − tL` has derivative `log t − log 2π − L`. -/
lemma phase_deriv (L : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => 2 * RSInt.rsThetaMain t - t * L)
      (Real.log x - Real.log (2 * π) - L) x := by
  have h1 : HasDerivAt (fun t => t * Real.log t) (Real.log x + 1) x :=
    ((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx.ne')).congr_deriv
      (by rw [mul_inv_cancel₀ hx.ne']; ring)
  have hfun : (fun t => 2 * RSInt.rsThetaMain t - t * L) =
      fun t => t * Real.log t - t * (Real.log (2 * π) + 1 + L) - π / 4 := by
    funext t; unfold RSInt.rsThetaMain; ring
  rw [hfun]
  exact ((h1.sub (hasDerivAt_mul_const _)).sub_const _).congr_deriv (by ring)

/-- First-derivative test for the phase `2θ(t) − tL` on `[a, b] ⊂ (0, ∞)`. -/
lemma fdt_X (L : ℝ) {a b lam : ℝ} (ha : 0 < a) (hab : a ≤ b) (hlam : 0 < lam)
    (hl : lam ≤ Real.log a - Real.log (2 * π) - L) :
    |∫ x in a..b, Real.cos (2 * RSInt.rsThetaMain x - x * L)| ≤ 2 / lam := by
  have hpos : ∀ x ∈ Set.Icc a b, 0 < x := fun x hx => ha.trans_le hx.1
  refine fdt (φ := fun t => 2 * RSInt.rsThetaMain t - t * L)
    (φ' := fun x => Real.log x - Real.log (2 * π) - L) (φ'' := fun x => x⁻¹) hab hlam
    (fun x hx => phase_deriv L (hpos x hx))
    (fun x hx => ((Real.hasDerivAt_log (hpos x hx).ne').sub_const _).sub_const _)
    (continuousOn_inv₀.mono fun x hx => (hpos x hx).ne')
    (fun x hx => (inv_pos.2 (hpos x hx)).le) fun x hx => ?_
  have := Real.log_le_log ha hx.1
  linarith

lemma log_two_pi_sq {n : ℕ} (hn : 1 ≤ n) :
    Real.log (2 * π * (n : ℝ) ^ 2) = Real.log (2 * π) + 2 * Real.log n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring

/-- The integrand of `Xz`. -/
noncomputable def gX (m n : ℕ) (t : ℝ) : ℝ :=
  w m n * Real.cos (2 * RSInt.rsThetaMain t - t * (Real.log m + Real.log n))

lemma theta_cont : Continuous RSInt.rsThetaMain := by
  have : RSInt.rsThetaMain = fun t => (t * Real.log t) / 2 - t / 2 * Real.log (2 * π) - t / 2 -
      π / 8 := by
    funext t; unfold RSInt.rsThetaMain; ring
  rw [this]; have := Real.continuous_mul_log; fun_prop

lemma gX_cont (m n : ℕ) : Continuous (gX m n) := by
  unfold gX; have := theta_cont; fun_prop

lemma gX_bound {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {c T : ℝ} (hτ : τ m n ≤ c) (hcT : c ≤ T) :
    |∫ t in c..T, gX m n t| ≤ B m n := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcm : 2 * π * (m : ℝ) ^ 2 ≤ c := (le_max_left _ _).trans hτ
  have hcn : 2 * π * (n : ℝ) ^ 2 ≤ c := (le_max_right _ _).trans hτ
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hcm
  by_cases hne : m = n
  · subst hne
    -- diagonal: weight `1/m`, phase derivative `log (t / 2πm²) ≥ 0`
    have hB : B m m = 15 := by simp [B]
    rw [hB]
    simp only [gX]
    rw [intervalIntegral.integral_const_mul, abs_mul, w_diag m, abs_of_pos (by positivity)]
    set L := Real.log m + Real.log m with hL
    suffices h : |∫ t in c..T, Real.cos (2 * RSInt.rsThetaMain t - t * L)| ≤
        (4 * π + 2) * m by
      calc 1 / (m : ℝ) * |∫ t in c..T, Real.cos (2 * RSInt.rsThetaMain t - t * L)|
          ≤ 1 / m * ((4 * π + 2) * m) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = 4 * π + 2 := by field_simp
        _ ≤ 15 := by linarith [Real.pi_lt_d2]
    set d := 2 * π * (m : ℝ) ^ 2 * Real.exp (1 / m) with hd_def
    have hexp : Real.exp (1 / m) - 1 ≤ 2 / m := by
      have h1m : |(1 : ℝ) / m| ≤ 1 := by
        rw [abs_of_pos (by positivity), div_le_one hm0]; exact_mod_cast hm
      have := Real.abs_exp_sub_one_le h1m
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / m)] at this
      have := le_abs_self (Real.exp (1 / m) - 1)
      have e2 : 2 * (1 / (m : ℝ)) = 2 / m := by ring
      linarith
    have hd : d - 2 * π * (m : ℝ) ^ 2 ≤ 4 * π * m := by
      have : d - 2 * π * (m : ℝ) ^ 2 = 2 * π * (m : ℝ) ^ 2 * (Real.exp (1 / m) - 1) := by
        rw [hd_def]; ring
      rw [this]
      calc 2 * π * (m : ℝ) ^ 2 * (Real.exp (1 / m) - 1) ≤ 2 * π * (m : ℝ) ^ 2 * (2 / m) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 4 * π * m := by field_simp; ring
    have hdm : 2 * π * (m : ℝ) ^ 2 ≤ d := by
      rw [hd_def]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
    have hcont : Continuous fun t => Real.cos (2 * RSInt.rsThetaMain t - t * L) := by
      have := theta_cont; fun_prop
    have triv : ∀ a b : ℝ, |∫ t in a..b, Real.cos (2 * RSInt.rsThetaMain t - t * L)| ≤
        |b - a| := by
      intro a b
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
        (f := fun t => Real.cos (2 * RSInt.rsThetaMain t - t * L))
        fun x _ => by simpa using Real.abs_cos_le_one _
      simpa using this
    have hfd : ∀ e, d ≤ e → e ≤ T →
        |∫ t in e..T, Real.cos (2 * RSInt.rsThetaMain t - t * L)| ≤ 2 * m := by
      intro e hde heT
      have he0 : 0 < e := lt_of_lt_of_le (by positivity) hde
      have := fdt_X L he0 heT (lam := 1 / m) (by positivity) (by
        have hld : Real.log d = Real.log (2 * π) + 2 * Real.log m + 1 / m := by
          rw [hd_def, Real.log_mul (by positivity) (by positivity), Real.log_exp,
            log_two_pi_sq hm]
        have := Real.log_le_log (by positivity) hde
        rw [hL]; linarith)
      rwa [div_div_eq_mul_div, div_one] at this
    rcases le_or_gt T d with hTd | hdT
    · refine (triv c T).trans ?_
      rw [abs_of_nonneg (by linarith)]
      nlinarith [Real.pi_pos]
    · rw [← intervalIntegral.integral_add_adjacent_intervals (b := max c d)
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
      refine (abs_add_le _ _).trans ?_
      have h1 := triv c (max c d)
      rw [abs_of_nonneg (sub_nonneg.2 (le_max_left c d) : (0 : ℝ) ≤ max c d - c)] at h1
      have h2 := hfd (max c d) (le_max_right _ _) (max_le hcT hdT.le)
      have h3 : max c d - c ≤ d - 2 * π * (m : ℝ) ^ 2 := by
        rcases le_total c d with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      nlinarith [Real.pi_pos]
  · refine weighted hm hn hne ?_
    have hlam : 0 < |Real.log m - Real.log n| := by
      refine abs_pos.2 (sub_ne_zero.2 fun h => hne ?_)
      have := Real.log_injOn_pos (Set.mem_Ioi.2 hm0) (Set.mem_Ioi.2 hn0) h
      exact_mod_cast this
    refine fdt_X _ hc0 hcT hlam ?_
    have h1 := Real.log_le_log (by positivity) hcm
    have h2 := Real.log_le_log (by positivity) hcn
    rw [log_two_pi_sq hm] at h1
    rw [log_two_pi_sq hn] at h2
    rw [abs_le]; constructor <;> linarith

lemma GzDz_eq (t : ℝ) : Gz t - Dz t = S gO t := by
  unfold Gz Dz S gO
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  set f : ℕ → ℝ := fun n => (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
    Real.cos (t * (Real.log m - Real.log n)) with hf
  have hsplit : ∀ n, f n = (if m = n then f n else 0) + (if m = n then 0 else w m n *
      Real.cos (t * (Real.log m - Real.log n))) := by
    intro n; split_ifs <;> simp [hf, w]
  rw [Finset.sum_congr rfl fun n _ => hsplit n, Finset.sum_add_distrib, Finset.sum_ite_eq,
    if_pos hm]
  have hfm : f m = 1 / m := by
    have := w_diag m
    simp only [w] at this
    simp only [hf, sub_self, mul_zero, Real.cos_zero, mul_one]
    exact this
  rw [hfm]; ring

lemma final_bound {T : ℝ} (hT : 509 ≤ T) :
    27 * (RSInt.rsNn T : ℝ) * (1 + Real.log (RSInt.rsNn T)) ≤
      27 * Real.sqrt T * (1 + Real.log T) := by
  have hT0 : 0 ≤ T := by linarith
  have hN : (RSInt.rsNn T : ℝ) ≤ Real.sqrt T :=
    (rsNn_le_sqrt hT0).trans (Real.sqrt_le_sqrt (div_le_self hT0 (by linarith [Real.pi_gt_three])))
  have hsT : Real.sqrt T ≤ T := by
    nlinarith [Real.sq_sqrt hT0, Real.sqrt_nonneg T]
  have hlog : Real.log (RSInt.rsNn T) ≤ Real.log T := by
    rcases Nat.eq_zero_or_pos (RSInt.rsNn T) with h | h
    · rw [h]; simp; exact Real.log_nonneg (by linarith)
    · exact Real.log_le_log (by exact_mod_cast h) (hN.trans hsT)
  have h0 : 0 ≤ 1 + Real.log (RSInt.rsNn T) := by
    linarith [Real.log_natCast_nonneg (RSInt.rsNn T)]
  have := Real.sqrt_nonneg T
  calc 27 * (RSInt.rsNn T : ℝ) * (1 + Real.log (RSInt.rsNn T))
      ≤ 27 * Real.sqrt T * (1 + Real.log (RSInt.rsNn T)) := by gcongr
    _ ≤ 27 * Real.sqrt T * (1 + Real.log T) := by gcongr


theorem sm_oscillatory_proof :
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable Gz volume a b) ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable Xz volume a b) ∧
    (∃ C : ℝ, ∀ T : ℝ, 509 ≤ T →
      |∫ t in (509 : ℝ)..T, (Gz t - Dz t)| ≤ C * Real.sqrt T * (1 + Real.log T)) ∧
    (∃ C : ℝ, ∀ T : ℝ, 509 ≤ T →
      |∫ t in (509 : ℝ)..T, Xz t| ≤ C * Real.sqrt T * (1 + Real.log T)) := by
  have hG : Gz = S (fun m n t => w m n * Real.cos (t * (Real.log m - Real.log n))) := rfl
  have hX : Xz = S gX := rfl
  refine ⟨fun a b ha hb => ?_, fun a b ha hb => ?_, ⟨27, fun T hT => ?_⟩, ⟨27, fun T hT => ?_⟩⟩
  · rw [hG]; exact S_ii _ (fun m n => by fun_prop) ha hb
  · rw [hX]; exact S_ii _ gX_cont ha hb
  · simp_rw [GzDz_eq]
    refine (S_bound gO gO_cont B (by norm_num) hT fun m hm n hn c _ hcT =>
      gO_bound (Finset.mem_Icc.1 hm).1 (Finset.mem_Icc.1 hn).1 hcT).trans ?_
    exact (B_sum _).trans (final_bound hT)
  · rw [hX]
    refine (S_bound gX gX_cont B (by norm_num) hT fun m hm n hn c hc hcT =>
      gX_bound (Finset.mem_Icc.1 hm).1 (Finset.mem_Icc.1 hn).1 hc hcT).trans ?_
    exact (B_sum _).trans (final_bound hT)

end SMOsc

open Complex MeasureTheory Filter Topology Set Asymptotics P2mLib.SecondMoment
open scoped Real ComplexConjugate


namespace SecondMomentProof

noncomputable section

lemma abs_sin_ge {x : ℝ} (hx : |x| ≤ π / 2) : 2 / π * |x| ≤ |Real.sin x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    have := Real.mul_le_sin h hx
    exact this.trans (le_abs_self _)
  · rw [abs_of_nonpos h] at hx ⊢
    have := Real.mul_le_sin (neg_nonneg.2 h) hx
    rw [Real.sin_neg] at this
    exact this.trans (neg_le_abs _)

lemma num_eq (p : ℝ) : Real.cos (2 * π * (p ^ 2 - p - 1 / 16)) =
    Real.sin (2 * π * ((p - 1 / 4) * (p - 3 / 4))) := by
  rw [← Real.cos_sub_pi_div_two]
  congr 1; ring

theorem psi_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (hc : Real.cos (2 * π * p) ≠ 0) :
    |RSInt.rsPsi p| ≤ 2 := by
  unfold RSInt.rsPsi
  rw [abs_div, div_le_iff₀ (abs_pos.2 hc), num_eq]
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hnum : |Real.sin (2 * π * ((p - 1 / 4) * (p - 3 / 4)))| ≤
      2 * π * (|p - 1 / 4| * |p - 3 / 4|) := by
    refine (Real.abs_sin_le_abs).trans ?_
    simp only [abs_mul, abs_two, abs_of_pos hpi, le_refl]
  rcases le_total p (1 / 2) with h | h
  · have hc' : Real.cos (2 * π * p) = Real.sin (2 * π * (1 / 4 - p)) := by
      rw [← Real.cos_pi_div_two_sub]; congr 1; ring
    have hx : |2 * π * (1 / 4 - p)| ≤ π / 2 := by
      rw [abs_le]; constructor <;> nlinarith
    have hs := abs_sin_ge hx
    rw [← hc'] at hs
    have e : |2 * π * (1 / 4 - p)| = 2 * π * |p - 1 / 4| := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π), abs_sub_comm]
    rw [e] at hs
    have h34 : |p - 3 / 4| ≤ 3 / 4 := by rw [abs_le]; constructor <;> linarith
    have ha := abs_nonneg (p - 1 / 4)
    have : 2 / π * (2 * π * |p - 1 / 4|) = 4 * |p - 1 / 4| := by field_simp; ring
    rw [this] at hs
    calc _ ≤ 2 * π * (|p - 1 / 4| * |p - 3 / 4|) := hnum
      _ ≤ 2 * π * (|p - 1 / 4| * (3 / 4)) := by gcongr
      _ ≤ 2 * (4 * |p - 1 / 4|) := by nlinarith
      _ ≤ _ := by linarith
  · have hc' : Real.cos (2 * π * p) = Real.sin (2 * π * (p - 3 / 4)) := by
      rw [← Real.cos_sub_pi_div_two]
      have : 2 * π * (p - 3 / 4) - π / 2 = 2 * π * p - 2 * π := by ring
      rw [this, Real.cos_sub_two_pi]
    have hx : |2 * π * (p - 3 / 4)| ≤ π / 2 := by
      rw [abs_le]; constructor <;> nlinarith
    have hs := abs_sin_ge hx
    rw [← hc'] at hs
    have e : |2 * π * (p - 3 / 4)| = 2 * π * |p - 3 / 4| := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
    rw [e] at hs
    have h14 : |p - 1 / 4| ≤ 3 / 4 := by rw [abs_le]; constructor <;> linarith
    have ha := abs_nonneg (p - 3 / 4)
    have : 2 / π * (2 * π * |p - 3 / 4|) = 4 * |p - 3 / 4| := by field_simp; ring
    rw [this] at hs
    calc _ ≤ 2 * π * (|p - 1 / 4| * |p - 3 / 4|) := hnum
      _ ≤ 2 * π * ((3 / 4) * |p - 3 / 4|) := by gcongr
      _ ≤ 2 * (4 * |p - 3 / 4|) := by nlinarith
      _ ≤ _ := by linarith





lemma rsFrac_nonneg (t : ℝ) : 0 ≤ RSInt.rsFrac t := by
  unfold RSInt.rsFrac RSInt.rsNn RSInt.rsAlpha
  linarith [Nat.floor_le (Real.sqrt_nonneg (t / (2 * π)))]

lemma rsFrac_lt_one (t : ℝ) : RSInt.rsFrac t < 1 := by
  unfold RSInt.rsFrac RSInt.rsNn
  linarith [Nat.lt_floor_add_one (RSInt.rsAlpha t)]

lemma GammaR_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Complex.Gamma_conj]
  have h1 : -conj s / 2 = conj (-s / 2) := by simp [map_div₀, map_ofNat]
  have h2 : conj s / 2 = conj (s / 2) := by simp [map_div₀, map_ofNat]
  rw [h1, h2, Complex.cpow_conj _ _ (by simp [Complex.arg_ofReal_of_nonneg Real.pi_pos.le,
    Real.pi_ne_zero.symm])]
  simp

lemma completed_conj (s : ℂ) (h0 : s ≠ 0) (hre : 0 < s.re) :
    completedRiemannZeta (conj s) = conj (completedRiemannZeta s) := by
  have hc0 : conj s ≠ 0 := by simpa using h0
  have hre' : 0 < (conj s).re := by simpa using hre
  have e1 := riemannZeta_def_of_ne_zero h0
  have e2 := riemannZeta_def_of_ne_zero hc0
  have g1 := Gammaℝ_ne_zero_of_re_pos hre
  have g2 := Gammaℝ_ne_zero_of_re_pos hre'
  rw [eq_div_iff g1] at e1
  rw [eq_div_iff g2] at e2
  rw [← e1, ← e2, riemannZeta_conj, GammaR_conj, map_mul]

lemma completed_im_zero (t : ℝ) : (completedRiemannZeta ((1 / 2 : ℂ) + t * I)).im = 0 := by
  set s : ℂ := (1 / 2 : ℂ) + t * I
  have h0 : s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [s] at this
  have hre : 0 < s.re := by simp [s]
  have hcs : conj s = 1 - s := by
    apply Complex.ext <;> simp [s]; norm_num
  have := completed_conj s h0 hre
  rw [hcs, completedRiemannZeta_one_sub] at this
  exact Complex.conj_eq_iff_im.1 this.symm
theorem bad_countable :
    (Set.Ici (509 : ℝ) ∩ {t : ℝ | ¬ (0 < RSInt.rsFrac t ∧ Real.cos (2 * π * RSInt.rsFrac t) ≠ 0)}).Countable := by
  have hc : (Set.range (fun N : ℕ => 2 * π * (N : ℝ) ^ 2) ∪
      Set.range (fun q : ℕ × ℤ => 2 * π * ((q.1 : ℝ) + (2 * q.2 + 1) / 4) ^ 2)).Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  refine hc.mono ?_
  rintro t ⟨ht, hbad⟩
  simp only [Set.mem_Ici] at ht
  simp only [Set.mem_ofPred_eq, not_and_or, not_lt, not_not] at hbad
  have ht0 : 0 ≤ t / (2 * π) := by positivity
  have hα : t = 2 * π * ((RSInt.rsNn t : ℝ) + RSInt.rsFrac t) ^ 2 := by
    have : (RSInt.rsNn t : ℝ) + RSInt.rsFrac t = RSInt.rsAlpha t := by
      unfold RSInt.rsFrac; ring
    rw [this, RSInt.rsAlpha, Real.sq_sqrt ht0]
    field_simp
  rcases hbad with h | h
  · left
    have : RSInt.rsFrac t = 0 := le_antisymm h (rsFrac_nonneg t)
    refine ⟨RSInt.rsNn t, ?_⟩
    simp only
    rw [this, add_zero] at hα; exact hα.symm
  · right
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h
    have hp : RSInt.rsFrac t = (2 * k + 1) / 4 := by
      have hpi := Real.pi_pos
      field_simp at hk ⊢
      nlinarith
    refine ⟨(RSInt.rsNn t, k), ?_⟩
    simp only
    rw [hp] at hα; exact hα.symm





/-- Off the bad set, `‖ζ(1/2+it)‖ = |R|` for a real `R` within `9 t^{-1/4}` of `Fz t`. -/
lemma rs_approx (t : ℝ) (ht : 509 ≤ t) (hp : 0 < RSInt.rsFrac t)
    (hcos : Real.cos (2 * π * RSInt.rsFrac t) ≠ 0) :
    ∃ R : ℝ, ‖riemannZeta (1 / 2 + t * I)‖ = |R| ∧ |R - Fz t| ≤ 9 * t ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨M, φ, hM, hG, hφ, hb⟩ := RSSeam.rs_Z_C0_seam ht hp hcos
  set s : ℂ := (1 / 2 : ℂ) + t * I with hs
  have h0 : s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [s] at this
  have enorm1 : ‖cexp (I * φ)‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hz : ‖riemannZeta s‖ = |(completedRiemannZeta s).re / M| := by
    rw [riemannZeta_def_of_ne_zero h0, norm_div, hG, norm_mul, enorm1,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, abs_div, abs_of_pos hM]
    congr 1
    have := completed_im_zero t
    rw [← hs] at this
    conv_lhs => rw [← Complex.re_add_im (completedRiemannZeta s), this]
    simp
  refine ⟨(completedRiemannZeta s).re / M, hz, ?_⟩
  have hpos : (0 : ℝ) < t := by linarith
  set u := t ^ (-(1 / 4 : ℝ)) with hu
  have hu0 : 0 < u := by positivity
  -- the phase error: |2Σ a_n cos(φ - t log n) - Fz t| ≤ 2 t^{-1/2} ≤ 2u
  have hN : (RSInt.rsNn t : ℝ) ≤ Real.sqrt t := by
    refine (rsNn_le_sqrt hpos.le).trans (Real.sqrt_le_sqrt ?_)
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
  have hphase : |2 * ∑ n ∈ Finset.Icc 1 (RSInt.rsNn t), (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.cos (φ - t * Real.log n) - Fz t| ≤ 2 * u := by
    unfold Fz
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_two]
    have hterm : ∀ n ∈ Finset.Icc 1 (RSInt.rsNn t), |(n : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.cos (φ - t * Real.log n) - (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.cos (RSInt.rsThetaMain t - t * Real.log n)| ≤ 1 / t := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      have ha : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
      have hc := Real.abs_cos_sub_cos_le (φ - t * Real.log n) (RSInt.rsThetaMain t - t * Real.log n)
      have : |φ - t * Real.log n - (RSInt.rsThetaMain t - t * Real.log n)| ≤ 1 / t := by
        rw [show φ - t * Real.log n - (RSInt.rsThetaMain t - t * Real.log n) =
          φ - RSInt.rsThetaMain t by ring]; exact hφ
      calc _ ≤ 1 * (1 / t) := by
            apply mul_le_mul ha (hc.trans this) (abs_nonneg _) zero_le_one
        _ = 1 / t := one_mul _
    have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
    have hsq : Real.sqrt t / t ≤ u := by
      rw [hu, Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one,
        ← Real.rpow_add hpos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have : (RSInt.rsNn t : ℝ) * (1 / t) ≤ u := by
      calc (RSInt.rsNn t : ℝ) * (1 / t) ≤ Real.sqrt t * (1 / t) := by gcongr
        _ = Real.sqrt t / t := by ring
        _ ≤ u := hsq
    linarith
  -- the Ψ correction: ≤ 4u
  have hpsi := psi_bound _ (rsFrac_nonneg t) (rsFrac_lt_one t) hcos
  have hscale : (t / (2 * π)) ^ (-(1 / 4 : ℝ)) ≤ 2 * u := by
    rw [Real.div_rpow hpos.le (by positivity), hu, div_eq_mul_inv, ← Real.rpow_neg (by positivity),
      neg_neg, mul_comm]
    gcongr
    calc (2 * π) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) := by
          gcongr; nlinarith [Real.pi_lt_four]
      _ = 2 := by
          rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hsign : |(-1 : ℝ) ^ (RSInt.rsNn t + 1)| = 1 := by simp
  have hterm : |(-1 : ℝ) ^ (RSInt.rsNn t + 1) * (t / (2 * π)) ^ (-(1 / 4 : ℝ)) *
      RSInt.rsPsi (RSInt.rsFrac t)| ≤ 4 * u := by
    rw [abs_mul, abs_mul, hsign, one_mul, abs_of_nonneg (by positivity)]
    nlinarith [abs_nonneg (RSInt.rsPsi (RSInt.rsFrac t)),
      (by positivity : (0 : ℝ) ≤ (t / (2 * π)) ^ (-(1 / 4 : ℝ)))]
  -- the RS remainder: 13/5 t^{-3/4} ≤ 3u
  have hrem : 13 / 5 * t ^ (-(3 / 4 : ℝ)) ≤ 3 * u := by
    have : t ^ (-(3 / 4 : ℝ)) ≤ u :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have := abs_sub_le ((completedRiemannZeta s).re / M)
    (2 * ∑ n ∈ Finset.Icc 1 (RSInt.rsNn t), (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.cos (φ - t * Real.log n) +
      (-1 : ℝ) ^ (RSInt.rsNn t + 1) * (t / (2 * π)) ^ (-(1 / 4 : ℝ)) * RSInt.rsPsi (RSInt.rsFrac t))
    (Fz t)
  have h2 := abs_add_le (2 * ∑ n ∈ Finset.Icc 1 (RSInt.rsNn t), (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.cos (φ - t * Real.log n) - Fz t)
    ((-1 : ℝ) ^ (RSInt.rsNn t + 1) * (t / (2 * π)) ^ (-(1 / 4 : ℝ)) * RSInt.rsPsi (RSInt.rsFrac t))
  have e : 2 * ∑ n ∈ Finset.Icc 1 (RSInt.rsNn t), (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.cos (φ - t * Real.log n) +
      (-1 : ℝ) ^ (RSInt.rsNn t + 1) * (t / (2 * π)) ^ (-(1 / 4 : ℝ)) * RSInt.rsPsi (RSInt.rsFrac t) -
      Fz t = (2 * ∑ n ∈ Finset.Icc 1 (RSInt.rsNn t), (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.cos (φ - t * Real.log n) - Fz t) +
      (-1 : ℝ) ^ (RSInt.rsNn t + 1) * (t / (2 * π)) ^ (-(1 / 4 : ℝ)) *
        RSInt.rsPsi (RSInt.rsFrac t) := by ring
  rw [e] at this
  linarith

/-- Off the bad set, `|‖ζ‖² − F²| ≤ 18 |F| t^{-1/4} + 81 t^{-1/2}`. -/
lemma pointwise_sq (t : ℝ) (ht : 509 ≤ t) (hp : 0 < RSInt.rsFrac t)
    (hcos : Real.cos (2 * π * RSInt.rsFrac t) ≠ 0) :
    |‖riemannZeta (1 / 2 + t * I)‖ ^ 2 - Fz t ^ 2| ≤
      18 * |Fz t| * t ^ (-(1 / 4 : ℝ)) + 81 * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨R, hR, hb⟩ := rs_approx t ht hp hcos
  have hpos : (0 : ℝ) < t := by linarith
  have hu2 : t ^ (-(1 / 2 : ℝ)) = (t ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
  rw [hR, sq_abs, hu2]
  set u := t ^ (-(1 / 4 : ℝ))
  have h1 : |R ^ 2 - Fz t ^ 2| = |R - Fz t| * |R + Fz t| := by
    rw [← abs_mul]; ring_nf
  have h2 : |R + Fz t| ≤ |R - Fz t| + 2 * |Fz t| := by
    calc |R + Fz t| = |(R - Fz t) + 2 * Fz t| := by ring_nf
      _ ≤ |R - Fz t| + |2 * Fz t| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_two]
  rw [h1]
  have := abs_nonneg (R - Fz t)
  have := abs_nonneg (R + Fz t)
  calc |R - Fz t| * |R + Fz t| ≤ (9 * u) * (9 * u + 2 * |Fz t|) := by
        apply mul_le_mul hb (h2.trans (by linarith)) (abs_nonneg _) (by positivity)
    _ = 18 * |Fz t| * u + 81 * u ^ 2 := by ring

/-! ## Diagonal (worker piece) -/
-- p2m: merged-from Sol_SM_diagonal.lean

/-- `Dz` is monotone: the cut `N(t)` grows with `t` and every term is positive. -/
private lemma Dz_mono : Monotone Dz := by
  intro s t hst
  unfold Dz
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (rsNn_mono hst))
    (fun n _ _ => by positivity)

private lemma Dz_eq_harmonic (t : ℝ) : Dz t = (harmonic (RSInt.rsNn t) : ℝ) := by
  rw [harmonic_eq_sum_Icc]; unfold Dz; push_cast; simp [one_div]

private lemma tendsto_rsAlpha : Tendsto RSInt.rsAlpha atTop atTop := by
  unfold RSInt.rsAlpha
  exact Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (by positivity))

/-- `Dz t − ½ log t → γ − ½ log 2π`. -/
private lemma tendsto_Dz_sub_log :
    Tendsto (fun t => Dz t - Real.log t / 2) atTop
      (𝓝 (Real.eulerMascheroniConstant - Real.log (2 * Real.pi) / 2)) := by
  have hN : Tendsto (fun t => RSInt.rsNn t) atTop atTop :=
    tendsto_nat_floor_atTop.comp tendsto_rsAlpha
  have h1 := Real.tendsto_harmonic_sub_log.comp hN
  have h2 : Tendsto (fun t => Real.log ((RSInt.rsNn t : ℝ) / RSInt.rsAlpha t)) atTop (𝓝 0) := by
    have := (tendsto_nat_floor_div_atTop (R := ℝ)).comp tendsto_rsAlpha
    have h := ((Real.continuousAt_log one_ne_zero).tendsto).comp this
    rw [Real.log_one] at h
    exact h
  have h3 := (h1.add h2).add_const (-(Real.log (2 * Real.pi) / 2))
  rw [add_zero, ← sub_eq_add_neg] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * Real.pi)] with t ht
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hN : (1 : ℝ) ≤ RSInt.rsNn t := by
    exact_mod_cast (le_rsNn_iff 1 ht0.le).2 (by simpa using ht)
  have hq : 0 < t / (2 * Real.pi) := div_pos ht0 (by positivity)
  have hα : 0 < RSInt.rsAlpha t := Real.sqrt_pos.2 hq
  have hlogα : Real.log (RSInt.rsAlpha t) = (Real.log t - Real.log (2 * Real.pi)) / 2 := by
    unfold RSInt.rsAlpha
    rw [Real.log_sqrt hq.le, Real.log_div ht0.ne' (by positivity)]
  simp only [Function.comp]
  rw [Real.log_div (zero_lt_one.trans_le hN).ne' hα.ne', hlogα, Dz_eq_harmonic]
  ring

/-- Cesàro: if `h → 0` and `h` is locally integrable, `∫_a^T h = o(T)`. -/
private lemma integral_isLittleO {h : ℝ → ℝ} (a : ℝ)
    (hint : ∀ T, IntervalIntegrable h volume a T) (hlim : Tendsto h atTop (𝓝 0)) :
    (fun T => ∫ t in a..T, h t) =o[atTop] (fun T : ℝ => T) := by
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.1 hlim) (ε / 2) (by positivity)
  set T₂ := max a T₁
  set C := |∫ t in a..T₂, h t|
  filter_upwards [eventually_ge_atTop T₂, eventually_ge_atTop (2 * C / ε + |T₂|),
    eventually_ge_atTop 0] with T hT hTC hT0
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint T₂)
    ((hint T₂).symm.trans (hint T))]
  have hbound : ‖∫ t in T₂..T, h t‖ ≤ ε / 2 * |T - T₂| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le hT] at ht
    have := hT₁ t (le_trans (le_max_right _ _) ht.1.le)
    rw [dist_zero_right] at this
    exact this.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hT0]
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hT)] at hbound
  have hCε : ε / 2 * (2 * C / ε) = C := by field_simp
  have h1 : ε / 2 * (2 * C / ε + |T₂|) ≤ ε / 2 * T := mul_le_mul_of_nonneg_left hTC (by positivity)
  have h2 : 0 ≤ ε / 2 * (|T₂| + T₂) := mul_nonneg (by positivity) (by linarith [neg_abs_le T₂])
  calc |(∫ t in a..T₂, h t) + ∫ t in T₂..T, h t| ≤ C + |∫ t in T₂..T, h t| := abs_add_le _ _
    _ ≤ ε * T := by nlinarith

theorem sm_diagonal :
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable Dz volume a b) ∧
    ∃ κ : ℝ, (fun T : ℝ => (∫ t in (509 : ℝ)..T, Dz t) - (T / 2 * Real.log T + κ * T))
      =o[atTop] (fun T : ℝ => T) := by
  refine ⟨fun a b _ _ => Dz_mono.intervalIntegrable, ?_⟩
  set κ₀ := Real.eulerMascheroniConstant - Real.log (2 * Real.pi) / 2
  refine ⟨κ₀ - 1 / 2, ?_⟩
  have hint : ∀ T, IntervalIntegrable (fun t => Dz t - Real.log t / 2 - κ₀) volume 509 T :=
    fun T => ((Dz_mono.intervalIntegrable).sub
      (intervalIntegral.intervalIntegrable_log'.div_const 2)).sub intervalIntegrable_const
  have hmain := integral_isLittleO 509 hint (by
    have := tendsto_Dz_sub_log.sub_const κ₀; rwa [sub_self] at this)
  have hc : (fun _ : ℝ => (-(509 * Real.log 509 - 509) / 2 - 509 * κ₀ : ℝ)) =o[atTop]
      (fun T : ℝ => T) := isLittleO_const_id_atTop _
  refine (hmain.add hc).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards with T
  have h1 : IntervalIntegrable Dz volume 509 T := Dz_mono.intervalIntegrable
  have h2 : IntervalIntegrable (fun t => Real.log t / 2) volume 509 T :=
    intervalIntegral.intervalIntegrable_log'.div_const 2
  rw [intervalIntegral.integral_sub (h1.sub h2) intervalIntegrable_const,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_div, integral_log,
    intervalIntegral.integral_const, smul_eq_mul]
  ring


/-! ## Off-diagonal and `X` (worker piece) -/
theorem sm_oscillatory :
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable Gz volume a b) ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable Xz volume a b) ∧
    (∃ C : ℝ, ∀ T : ℝ, 509 ≤ T →
      |∫ t in (509 : ℝ)..T, (Gz t - Dz t)| ≤ C * Real.sqrt T * (1 + Real.log T)) ∧
    (∃ C : ℝ, ∀ T : ℝ, 509 ≤ T →
      |∫ t in (509 : ℝ)..T, Xz t| ≤ C * Real.sqrt T * (1 + Real.log T)) :=
  SMOsc.sm_oscillatory_proof

/-! ## Assembly -/

lemma zeta_sq_cont : Continuous (fun t : ℝ => ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) := by
  refine Continuous.pow (continuous_norm.comp ?_) 2
  rw [continuous_iff_continuousAt]; intro t
  have h1 : (1 / 2 + (t : ℂ) * I) ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  exact ContinuousAt.comp (f := fun t : ℝ => (1 / 2 + (t : ℂ) * I))
    (differentiableAt_riemannZeta h1).continuousAt (by fun_prop)

/-- `T^a (1 + log T) = o(T)` for `a < 1`. -/
lemma rpow_mul_log_isLittleO {a : ℝ} (ha : a < 1) :
    (fun T : ℝ => T ^ a * (1 + Real.log T)) =o[atTop] (fun T : ℝ => T) := by
  have h1 : (fun T : ℝ => 1 + Real.log T) =o[atTop] (fun T : ℝ => T ^ (1 - a)) :=
    (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - a))))).add
      (isLittleO_log_rpow_atTop (by linarith))
  have h2 := (isBigO_refl (fun T : ℝ => T ^ a) atTop).mul_isLittleO h1
  refine h2.congr' (EventuallyEq.refl _ _) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [← Real.rpow_add hT]; simp

/-- AM-GM absorbs the cross term `|F| t^{-1/4}` with weight `ε`. -/
lemma pointwise_eps (t : ℝ) (ht : 509 ≤ t) (hp : 0 < RSInt.rsFrac t)
    (hcos : Real.cos (2 * π * RSInt.rsFrac t) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    |‖riemannZeta (1 / 2 + t * I)‖ ^ 2 - Fz t ^ 2| ≤
      18 * ε * Fz t ^ 2 + (81 + 9 / (2 * ε)) * t ^ (-(1 / 2 : ℝ)) := by
  have h := pointwise_sq t ht hp hcos
  have hpos : (0 : ℝ) < t := by linarith
  have hu2 : t ^ (-(1 / 2 : ℝ)) = (t ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
  rw [hu2] at h ⊢
  set u := t ^ (-(1 / 4 : ℝ))
  have key : |Fz t| * u ≤ ε * Fz t ^ 2 + u ^ 2 / (4 * ε) := by
    have hsq : 0 ≤ (2 * ε * |Fz t| - u) ^ 2 := sq_nonneg _
    rw [show ε * Fz t ^ 2 + u ^ 2 / (4 * ε) = (4 * ε ^ 2 * |Fz t| ^ 2 + u ^ 2) / (4 * ε) by
      rw [sq_abs]; field_simp; try ring, le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg (Fz t)]
  have : 18 * |Fz t| * u ≤ 18 * ε * Fz t ^ 2 + 9 / (2 * ε) * u ^ 2 := by
    have e : 9 / (2 * ε) * u ^ 2 = 18 * (u ^ 2 / (4 * ε)) := by field_simp; ring
    rw [e]; nlinarith
  linarith

/-- The real arithmetic behind the error bound, in plain variables (`q = T^{1/4}`, `L = log T`). -/
lemma arith_bound {q L d o1 o2 κ C1 C2 F E : ℝ} (hq1 : 1 ≤ q) (hL : 0 ≤ L)
    (hF : F = 2 * (d + (q ^ 4 / 2 * L + κ * q ^ 4)) + 2 * o1 + 2 * o2)
    (hO1 : |o1| ≤ C1 * q ^ 2 * (1 + L)) (hO2 : |o2| ≤ C2 * q ^ 2 * (1 + L))
    (hE : E ≤ 18 * q⁻¹ * F + (81 + 9 / 2 * q) * (2 * q ^ 2)) :
    E ≤ (18 + 36 * |κ| + 36 * (|C1| + |C2|) + 171) * (q ^ 3 * (1 + L)) + 36 * |d| := by
  have hq0 : 0 < q := by linarith
  have h1L : (0 : ℝ) ≤ 1 + L := by linarith
  have hq2 : 0 ≤ q ^ 2 := by positivity
  have a1 : o1 ≤ |C1| * q ^ 2 * (1 + L) :=
    (le_abs_self _).trans (hO1.trans (by gcongr; exact le_abs_self _))
  have a2 : o2 ≤ |C2| * q ^ 2 * (1 + L) :=
    (le_abs_self _).trans (hO2.trans (by gcongr; exact le_abs_self _))
  have a3 : κ * q ^ 4 ≤ |κ| * q ^ 4 := by gcongr; exact le_abs_self _
  have a4 : d ≤ |d| := le_abs_self _
  have hFle : F ≤ 2 * |d| + q ^ 4 * L + 2 * |κ| * q ^ 4 + 2 * (|C1| + |C2|) * q ^ 2 * (1 + L) := by
    rw [hF]; linarith
  have step : E ≤ 18 * q⁻¹ * (2 * |d| + q ^ 4 * L + 2 * |κ| * q ^ 4 +
      2 * (|C1| + |C2|) * q ^ 2 * (1 + L)) + (81 + 9 / 2 * q) * (2 * q ^ 2) :=
    hE.trans (by gcongr)
  have e1 : q⁻¹ * q ^ 4 = q ^ 3 := by field_simp
  have e2 : q⁻¹ * q ^ 2 = q := by field_simp
  have hq3 : q ≤ q ^ 3 := by nlinarith
  have hq23 : q ^ 2 ≤ q ^ 3 := by nlinarith
  have hqi1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hd : q⁻¹ * |d| ≤ |d| := by nlinarith [abs_nonneg d, inv_pos.2 hq0]
  have hab : 0 ≤ |C1| + |C2| := by positivity
  have expand : 18 * q⁻¹ * (2 * |d| + q ^ 4 * L + 2 * |κ| * q ^ 4 +
      2 * (|C1| + |C2|) * q ^ 2 * (1 + L)) + (81 + 9 / 2 * q) * (2 * q ^ 2) =
      36 * (q⁻¹ * |d|) + 18 * q ^ 3 * L + 36 * |κ| * q ^ 3 +
        36 * (|C1| + |C2|) * q * (1 + L) + 162 * q ^ 2 + 9 * q ^ 3 := by
    calc _ = 36 * (q⁻¹ * |d|) + 18 * (q⁻¹ * q ^ 4) * L + 36 * |κ| * (q⁻¹ * q ^ 4) +
          36 * (|C1| + |C2|) * (q⁻¹ * q ^ 2) * (1 + L) + 162 * q ^ 2 + 9 * q ^ 3 := by ring
      _ = _ := by rw [e1, e2]
  have hq3n : 0 ≤ q ^ 3 := by positivity
  have t1 : 18 * q ^ 3 * L ≤ 18 * (q ^ 3 * (1 + L)) := by nlinarith
  have t2 : 36 * |κ| * q ^ 3 ≤ 36 * |κ| * (q ^ 3 * (1 + L)) := by
    have := mul_nonneg (abs_nonneg κ) (mul_nonneg hq3n hL); nlinarith
  have t3 : 36 * (|C1| + |C2|) * q * (1 + L) ≤ 36 * (|C1| + |C2|) * (q ^ 3 * (1 + L)) := by
    have := mul_le_mul_of_nonneg_right hq3 h1L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 36 * (|C1| + |C2|))
    linarith
  have t4 : 162 * q ^ 2 + 9 * q ^ 3 ≤ 171 * (q ^ 3 * (1 + L)) := by
    have := mul_nonneg hq3n hL; nlinarith
  rw [expand] at step
  linarith

theorem sm_main : ∃ c : ℕ → ℝ,
    (fun T : ℝ => (∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) -
        T * ∑ j ∈ Finset.range 2, c j * Real.log T ^ (1 - j))
      =o[atTop] (fun T : ℝ => T) := by
  obtain ⟨hGi, hXi, ⟨C1, hC1⟩, ⟨C2, hC2⟩⟩ := sm_oscillatory
  obtain ⟨hDi, κ, hκ⟩ := sm_diagonal
  refine ⟨fun j => if j = 0 then 1 else 2 * κ, ?_⟩
  set Z : ℝ → ℝ := fun t => ‖riemannZeta (1 / 2 + t * I)‖ ^ 2 with hZ
  have hZi : ∀ a b : ℝ, IntervalIntegrable Z volume a b :=
    fun a b => zeta_sq_cont.intervalIntegrable a b
  have hFi : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable (fun t => Fz t ^ 2) volume a b := by
    intro a b ha hb
    have := ((hGi a b ha hb).const_mul 2).add ((hXi a b ha hb).const_mul 2)
    exact this.congr fun t _ => (Fz_sq t).symm
  set dErr : ℝ → ℝ := fun T => (∫ t in (509 : ℝ)..T, Dz t) - (T / 2 * Real.log T + κ * T)
  set eErr : ℝ → ℝ := fun T => ∫ t in (509 : ℝ)..T, (Z t - Fz t ^ 2)
  -- exact decomposition for T ≥ 509
  have hdecomp : ∀ T : ℝ, 509 ≤ T →
      (∫ t in (0 : ℝ)..T, Z t) - T * ∑ j ∈ Finset.range 2,
          (fun j => if j = 0 then 1 else 2 * κ) j * Real.log T ^ (1 - j) =
        (∫ t in (0 : ℝ)..509, Z t) + 2 * dErr T + 2 * (∫ t in (509 : ℝ)..T, (Gz t - Dz t)) +
          2 * (∫ t in (509 : ℝ)..T, Xz t) + eErr T := by
    intro T hT
    have h0 : (0 : ℝ) ≤ 509 := by norm_num
    have hT0 : (0 : ℝ) ≤ T := by linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (hZi 0 509) (hZi 509 T)]
    have e1 : ∫ t in (509 : ℝ)..T, Z t = (∫ t in (509 : ℝ)..T, Fz t ^ 2) + eErr T := by
      simp only [eErr]
      rw [intervalIntegral.integral_sub (hZi 509 T) (hFi 509 T h0 hT0)]; ring
    have e2 : ∫ t in (509 : ℝ)..T, Fz t ^ 2 =
        2 * (∫ t in (509 : ℝ)..T, Gz t) + 2 * (∫ t in (509 : ℝ)..T, Xz t) := by
      simp_rw [Fz_sq]
      rw [intervalIntegral.integral_add ((hGi 509 T h0 hT0).const_mul 2)
        ((hXi 509 T h0 hT0).const_mul 2), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have e3 : ∫ t in (509 : ℝ)..T, (Gz t - Dz t) =
        (∫ t in (509 : ℝ)..T, Gz t) - ∫ t in (509 : ℝ)..T, Dz t :=
      intervalIntegral.integral_sub (hGi 509 T h0 hT0) (hDi 509 T h0 hT0)
    rw [e1, e2, e3]
    simp only [dErr, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    ring
  -- ∫ F² in terms of the three pieces
  have hFint : ∀ T : ℝ, 509 ≤ T → ∫ t in (509 : ℝ)..T, Fz t ^ 2 =
      2 * (dErr T + (T / 2 * Real.log T + κ * T)) + 2 * (∫ t in (509 : ℝ)..T, (Gz t - Dz t)) +
        2 * (∫ t in (509 : ℝ)..T, Xz t) := by
    intro T hT
    have h0 : (0 : ℝ) ≤ 509 := by norm_num
    have hT0 : (0 : ℝ) ≤ T := by linarith
    simp_rw [Fz_sq]
    rw [intervalIntegral.integral_add ((hGi 509 T h0 hT0).const_mul 2)
      ((hXi 509 T h0 hT0).const_mul 2), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hGi 509 T h0 hT0) (hDi 509 T h0 hT0)]
    simp only [dErr]; ring
  -- the error term
  have hE : ∀ T : ℝ, 509 ≤ T → |eErr T| ≤
      18 * T ^ (-(1 / 4 : ℝ)) * (∫ t in (509 : ℝ)..T, Fz t ^ 2) +
        (81 + 9 / 2 * T ^ (1 / 4 : ℝ)) * (2 * Real.sqrt T) := by
    intro T hT
    have h0 : (0 : ℝ) ≤ 509 := by norm_num
    have hT0 : 0 < T := by linarith
    set ε := T ^ (-(1 / 4 : ℝ)) with hεdef
    have hε : 0 < ε := by positivity
    have hinv : 9 / (2 * ε) = 9 / 2 * T ^ (1 / 4 : ℝ) := by
      rw [hεdef, Real.rpow_neg hT0.le]; field_simp
    have hrpowi : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 509 T :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hRi : IntervalIntegrable
        (fun t => 18 * ε * Fz t ^ 2 + (81 + 9 / (2 * ε)) * t ^ (-(1 / 2 : ℝ))) volume 509 T :=
      ((hFi 509 T h0 hT0.le).const_mul _).add (hrpowi.const_mul _)
    have hdiff : IntervalIntegrable (fun t => Z t - Fz t ^ 2) volume 509 T :=
      (hZi 509 T).sub (hFi 509 T h0 hT0.le)
    have hae : (fun t => |Z t - Fz t ^ 2|) ≤ᵐ[volume.restrict (Set.Icc 509 T)]
        (fun t => 18 * ε * Fz t ^ 2 + (81 + 9 / (2 * ε)) * t ^ (-(1 / 2 : ℝ))) := by
      have hc := bad_countable.ae_notMem (volume : Measure ℝ)
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hc] with t ht hmem
      have h509 : 509 ≤ t := hmem.1
      have hgood : 0 < RSInt.rsFrac t ∧ Real.cos (2 * π * RSInt.rsFrac t) ≠ 0 := by
        by_contra hb; exact ht ⟨h509, hb⟩
      exact pointwise_eps t h509 hgood.1 hgood.2 hε
    have h1 : |eErr T| ≤ ∫ t in (509 : ℝ)..T, |Z t - Fz t ^ 2| :=
      intervalIntegral.abs_integral_le_integral_abs hT
    have h2 := intervalIntegral.integral_mono_ae_restrict hT hdiff.abs hRi hae
    have h3 : ∫ t in (509 : ℝ)..T, (18 * ε * Fz t ^ 2 + (81 + 9 / (2 * ε)) * t ^ (-(1 / 2 : ℝ))) =
        18 * ε * (∫ t in (509 : ℝ)..T, Fz t ^ 2) +
          (81 + 9 / (2 * ε)) * ∫ t in (509 : ℝ)..T, t ^ (-(1 / 2 : ℝ)) := by
      rw [intervalIntegral.integral_add ((hFi 509 T h0 hT0.le).const_mul _) (hrpowi.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h4 : ∫ t in (509 : ℝ)..T, t ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt T := by
      rw [integral_rpow (Or.inl (by norm_num)), show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num,
        Real.sqrt_eq_rpow]
      have : 0 ≤ (509 : ℝ) ^ (1 / 2 : ℝ) := by positivity
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    have hcoef : 0 ≤ 81 + 9 / (2 * ε) := by positivity
    calc |eErr T| ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := h3
      _ ≤ 18 * ε * (∫ t in (509 : ℝ)..T, Fz t ^ 2) + (81 + 9 / (2 * ε)) * (2 * Real.sqrt T) := by
          gcongr
      _ = _ := by rw [hinv]
  -- the bound on eErr is o(T)
  set K : ℝ := 18 + 36 * |κ| + 36 * (|C1| + |C2|) + 171
  have hEB : ∀ T : ℝ, 509 ≤ T →
      |eErr T| ≤ K * (T ^ (3 / 4 : ℝ) * (1 + Real.log T)) + 36 * |dErr T| := by
    intro T hT
    have hT0 : 0 < T := by linarith
    have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    set q := T ^ (1 / 4 : ℝ) with hq
    have hq1 : 1 ≤ q := Real.one_le_rpow (by linarith) (by norm_num)
    have hq4 : q ^ 4 = T := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
    have hε : T ^ (-(1 / 4 : ℝ)) = q⁻¹ := by rw [Real.rpow_neg hT0.le]
    have hs : Real.sqrt T = q ^ 2 := by
      rw [Real.sqrt_eq_rpow, hq, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
    have h34 : T ^ (3 / 4 : ℝ) = q ^ 3 := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
    have hF := hFint T hT
    have hO1 := hC1 T hT
    have hO2 := hC2 T hT
    have hE' := hE T hT
    rw [hε, hs, ← hq] at hE'
    rw [hs] at hO1 hO2
    have hF' : ∫ t in (509 : ℝ)..T, Fz t ^ 2 = 2 * (dErr T + (q ^ 4 / 2 * Real.log T + κ * q ^ 4)) +
        2 * (∫ t in (509 : ℝ)..T, (Gz t - Dz t)) + 2 * (∫ t in (509 : ℝ)..T, Xz t) := by
      rw [hq4]; exact hF
    rw [h34]
    exact arith_bound hq1 hL hF' hO1 hO2 hE'
  have hlo34 := rpow_mul_log_isLittleO (a := 3 / 4) (by norm_num)
  have hlo12 := rpow_mul_log_isLittleO (a := 1 / 2) (by norm_num)
  have hEo : eErr =o[atTop] (fun T : ℝ => T) := by
    have hB : (fun T => K * (T ^ (3 / 4 : ℝ) * (1 + Real.log T)) + 36 * |dErr T|) =o[atTop]
        (fun T : ℝ => T) :=
      (hlo34.const_mul_left K).add ((hκ.abs_left).const_mul_left 36)
    refine IsBigO.trans_isLittleO ?_ hB
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 509] with T hT
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hEB T hT).trans (le_abs_self _)
  have hsq : ∀ C : ℝ, ∀ f : ℝ → ℝ, (∀ T : ℝ, 509 ≤ T → |f T| ≤ C * Real.sqrt T * (1 + Real.log T)) →
      f =o[atTop] (fun T : ℝ => T) := by
    intro C f hf
    refine IsBigO.trans_isLittleO ?_ hlo12
    refine IsBigO.of_bound |C| ?_
    filter_upwards [eventually_ge_atTop 509] with T hT
    have hT0 : 0 < T := by linarith
    have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
      abs_of_nonneg (by positivity : 0 ≤ Real.sqrt T * (1 + Real.log T))]
    refine (hf T hT).trans ?_
    rw [mul_assoc]; gcongr; exact le_abs_self _
  have hOff := hsq C1 (fun T => ∫ t in (509 : ℝ)..T, (Gz t - Dz t)) hC1
  have hX := hsq C2 (fun T => ∫ t in (509 : ℝ)..T, Xz t) hC2
  have hsum := ((((isLittleO_const_id_atTop (∫ t in (0 : ℝ)..509, Z t)).add
    (hκ.const_mul_left 2)).add (hOff.const_mul_left 2)).add (hX.const_mul_left 2)).add hEo
  refine hsum.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_ge_atTop 509] with T hT
  rw [hdecomp T hT]

end

end SecondMomentProof

open Complex Filter Asymptotics in
theorem solution :
    ∃ c : ℕ → ℝ,
      (fun T : ℝ => (∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) -
          T * ∑ j ∈ Finset.range 2, c j * Real.log T ^ (1 - j))
        =o[atTop] (fun T : ℝ => T) :=
  SecondMomentProof.sm_main
