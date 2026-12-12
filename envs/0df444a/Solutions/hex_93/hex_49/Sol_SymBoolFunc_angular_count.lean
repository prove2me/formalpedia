-- Prove2me | solution 1 for SymBoolFunc.angular_count
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:52.832481+00:00
-- url     : https://prove2.me/submissions/5d778fd0-410c-4520-96c1-8d3952e2d9fb

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Theorems.hex_aa.hex_60.Thm_SymBoolFunc_bernstein_walsh
import Theorems.hex_c4.hex_4f.Thm_SymBoolFunc_exists_arc_point_large
import Theorems.hex_e6.hex_d0.Thm_SymBoolFunc_two_pow_card_roots_mul_le

section

namespace SymBoolFunc

open Polynomial Metric
open scoped ComplexConjugate

/-- The maximum modulus principle for a polynomial on a closed disk. -/
theorem polynomial_norm_le_of_sphere (p : ℂ[X]) (z₀ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {B : ℝ}
    (hB : ∀ z : ℂ, ‖z - z₀‖ = ρ → ‖p.eval z‖ ≤ B) {z : ℂ} (hz : ‖z - z₀‖ ≤ ρ) :
    ‖p.eval z‖ ≤ B := by
  have hd : DiffContOnCl ℂ (fun w ↦ p.eval w) (ball z₀ ρ) :=
    (p.differentiable).diffContOnCl
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
  · intro w hw
    rw [frontier_ball z₀ hρ.ne'] at hw
    exact hB w (by simpa [dist_eq_norm] using hw)
  · rw [closure_ball z₀ hρ.ne']
    simpa [dist_eq_norm] using hz

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem norm_exp_I_sub_exp_I_le (a b : ℝ) :
    ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ ≤ |a - b| := by
  have h := norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
  have e : Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) =
      Complex.exp (b * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa using h

/-- Lemma `lem:angular-count`. If `deg A_∘ < m`, `|A_∘(0)| ≥ 1` and `|A_∘| ≤ e^h` on `𝕋`, then for
every `x ∈ 𝕋` and `s ≥ 0` the arc of angular radius `s` about `x` contains at most
`C(ms + √(mh))` zeros of `A_∘`, counted with multiplicity. -/
theorem angular_count__sol :
    ∃ Cang : ℝ, 0 < Cang ∧ ∀ (m : ℕ) (h : ℝ) (A : ℂ[X]), 1 ≤ m → 1 ≤ h → A.natDegree < m →
      1 ≤ ‖A.eval 0‖ → (∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ Real.exp h) →
      ∀ x : ℂ, ‖x‖ = 1 → ∀ s : ℝ, 0 ≤ s →
        ((A.roots.filter (fun z ↦ ‖z‖ = 1 ∧ circDist z x ≤ s)).card : ℝ) ≤
          Cang * (m * s + Real.sqrt (m * h)) := by
  classical
  refine ⟨14, by norm_num, ?_⟩
  intro m h A hm hh hdeg hA0 hT x hx s hs
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hAne : A ≠ 0 := by rintro rfl; simp at hA0; linarith
  have hsq0 : 0 ≤ Real.sqrt (m * h) := Real.sqrt_nonneg _
  have hcardle : ((A.roots.filter (fun z ↦ ‖z‖ = 1 ∧ circDist z x ≤ s)).card : ℝ) ≤ m := by
    have h1 := Multiset.card_le_card (Multiset.filter_le (fun z ↦ ‖z‖ = 1 ∧ circDist z x ≤ s)
      A.roots)
    have h2 := card_roots' A
    have : (A.roots.filter (fun z ↦ ‖z‖ = 1 ∧ circDist z x ≤ s)).card ≤ m := by omega
    exact_mod_cast this
  by_cases hcase : 1 ≤ s ∨ (m : ℝ) ≤ h
  · refine hcardle.trans ?_
    rcases hcase with h1 | h1
    · nlinarith
    · have : (m : ℝ) ≤ Real.sqrt (m * h) := Real.le_sqrt_of_sq_le (by nlinarith)
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ m by linarith) hs]
  push Not at hcase
  obtain ⟨hs1, hhm⟩ := hcase
  set s' := max s (Real.sqrt (h / m)) with hs'
  have hs'pos : 0 < s' :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) (le_max_right _ _)
  have hsqrt1 : Real.sqrt (h / m) < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by rw [one_pow, div_lt_one (by linarith)]; exact hhm)
  have hs'1 : s' < 1 := max_lt hs1 hsqrt1
  -- a point of the arc where `A` is not too small
  set Ax := A.comp (C x * X) with hAx
  have hAxe : ∀ z, Ax.eval z = A.eval (x * z) := by intro z; simp [hAx, eval_comp]
  obtain ⟨θ₀, hθ₀, hlarge⟩ := exists_arc_point_large Ax (h := h) (by rw [hAxe, mul_zero]; exact hA0)
    (by linarith) (fun z hz ↦ by rw [hAxe]; exact hT _ (by rw [norm_mul, hx, hz, one_mul]))
    hs'pos (by linarith [Real.pi_gt_three])
  set z₀ := x * circleMap 0 1 θ₀ with hz₀
  rw [hAxe] at hlarge
  -- Bernstein–Walsh on the circle `|z - z₀| = 4s'`
  have hBW : ∀ z : ℂ, ‖z - z₀‖ = 4 * s' → ‖A.eval z‖ ≤ Real.exp (h + 4 * m * s') := by
    intro z hz
    have hz0n : ‖z₀‖ = 1 := by simp [hz₀, hx]
    have hzle : ‖z‖ ≤ 1 + 4 * s' := by
      calc ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_le_norm_sub_add z z₀
        _ = 1 + 4 * s' := by rw [hz, hz0n]; ring
    have h1 : ‖A.eval z‖ ≤ Real.exp h * (1 + 4 * s') ^ m := by
      by_cases hz1 : 1 ≤ ‖z‖
      · have := bernstein_walsh A (D := m) hdeg.le 0 one_pos (fun w hw ↦ hT w (by simpa using hw))
          (by simpa using hz1)
        simp only [sub_zero, div_one] at this
        refine this.trans ?_
        gcongr
      · have := polynomial_norm_le_of_sphere A 0 one_pos (fun w hw ↦ hT w (by simpa using hw))
          (by simp; linarith)
        refine this.trans ?_
        have : 1 ≤ (1 + 4 * s') ^ m := one_le_pow₀ (by linarith)
        nlinarith [Real.exp_pos h]
    refine h1.trans ?_
    rw [Real.exp_add]
    gcongr
    calc (1 + 4 * s') ^ m ≤ (Real.exp (4 * s')) ^ m := by
          gcongr; linarith [Real.add_one_le_exp (4 * s')]
      _ = Real.exp (4 * m * s') := by rw [← Real.exp_nat_mul]; ring_nf
  -- counting zeros near `z₀`
  have hcount := two_pow_card_roots_mul_le A z₀ (by positivity : (0 : ℝ) < 4 * s') hBW
  set k := (A.roots.filter fun a ↦ ‖a - z₀‖ ≤ 4 * s' / 2).card with hk
  have hklog : (k : ℝ) * Real.log 2 ≤ h + 4 * m * s' + π * h / s' := by
    have hpos : 0 < ‖A.eval z₀‖ := lt_of_lt_of_le (Real.exp_pos _) hlarge
    have h1 : (2 : ℝ) ^ k * Real.exp (-(π * h / s')) ≤ Real.exp (h + 4 * m * s') :=
      (mul_le_mul_of_nonneg_left hlarge (by positivity)).trans hcount
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp,
      Real.log_exp] at h2
    linarith
  -- the arc lies in the disk of radius `2s'` about `z₀`
  have hsub : ((A.roots.filter (fun z ↦ ‖z‖ = 1 ∧ circDist z x ≤ s)).card : ℝ) ≤ k := by
    have hle : (A.roots.filter (fun z ↦ ‖z‖ = 1 ∧ circDist z x ≤ s)) ≤
        (A.roots.filter fun a ↦ ‖a - z₀‖ ≤ 4 * s' / 2) := by
      apply Multiset.monotone_filter_right
      intro a ⟨ha1, hadist⟩
      have hax : a / x = Complex.exp ((Complex.arg (a / x) : ℂ) * Complex.I) := by
        have hn : ‖a / x‖ = 1 := by rw [norm_div, ha1, hx, div_one]
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (a / x), hn]
        simp
      have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; norm_num at hx
      have ha : a = x * Complex.exp ((Complex.arg (a / x) : ℂ) * Complex.I) := by
        rw [← hax]; field_simp
      rw [ha, hz₀, circleMap, ← mul_sub, norm_mul, hx, one_mul]
      simp only [zero_add, Complex.ofReal_one, one_mul]
      refine (norm_exp_I_sub_exp_I_le _ _).trans ?_
      have : |Complex.arg (a / x) - θ₀| ≤ |Complex.arg (a / x)| + |θ₀| := abs_sub _ _
      have hs's : s ≤ s' := le_max_left _ _
      unfold circDist at hadist
      linarith
    exact_mod_cast Multiset.card_le_card hle
  -- final arithmetic
  have hms' : m * s' ≤ m * s + Real.sqrt (m * h) := by
    rcases le_total s (Real.sqrt (h / m)) with hle | hle
    · rw [hs', max_eq_right hle]
      have : (m : ℝ) * Real.sqrt (h / m) = Real.sqrt (m * h) := by
        rw [show (m : ℝ) * h = m ^ 2 * (h / m) by field_simp, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by linarith)]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ m by linarith) hs]
    · rw [hs', max_eq_left hle]; linarith
  have hhs' : h / s' ≤ Real.sqrt (m * h) := by
    rw [div_le_iff₀ hs'pos]
    calc h = Real.sqrt (m * h) * Real.sqrt (h / m) := by
          rw [← Real.sqrt_mul (by positivity), show (m : ℝ) * h * (h / m) = h ^ 2 by field_simp,
            Real.sqrt_sq (by linarith)]
      _ ≤ Real.sqrt (m * h) * s' := by gcongr; exact le_max_right _ _
  have hhsq : h ≤ Real.sqrt (m * h) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hlog2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hπ : π < 3.15 := Real.pi_lt_d2
  have hkb : (k : ℝ) * 0.69 ≤ 4 * (m * s) + 9 * Real.sqrt (m * h) := by
    have h1 : π * h / s' ≤ 3.15 * Real.sqrt (m * h) := by
      rw [mul_div_assoc]; gcongr
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hms : 0 ≤ (m : ℝ) * s := by positivity
  calc _ ≤ (k : ℝ) := hsub
    _ ≤ 14 * (m * s + Real.sqrt (m * h)) := by nlinarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.angular_count__sol := @SymBoolFunc.angular_count__sol
