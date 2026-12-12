-- Prove2me | solution 1 for SymBoolFunc.step2_circle
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:52:54.405839+00:00
-- url     : https://prove2.me/submissions/923dfa13-3613-42d2-9c54-e37645857c5f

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
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Theorems.hex_c0.hex_ff.Thm_SymBoolFunc_monotone_weight
import Theorems.hex_51.hex_98.Thm_SymBoolFunc_saddle_point_bounds

section

namespace SymBoolFunc

open Polynomial Finset

/-- Lemma `lem:binomial-transform`(b): `S_f(z) = (1-z)^n (B f)(x(z))` for `z ≠ 1`. -/
theorem testGF_eval {n : ℕ} (hn : 0 < n) (f : ℂ[X]) {z : ℂ} (hz : z ≠ 1) :
    (testGF n f).eval z = (1 - z) ^ n * (binTransform n f).eval (xCoord n z) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hz' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have h1 : 1 / (2 * n : ℂ) * (n - xCoord n z) = -z / (1 - z) := by
    unfold xCoord; field_simp; ring
  have h2 : 1 / (2 * n : ℂ) * (n + xCoord n z) = 1 / (1 - z) := by
    unfold xCoord; field_simp; ring
  simp only [testGF, binTransform, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub,
    eval_add, h1, h2, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsplit : (1 - z) ^ n = (1 - z) ^ k * (1 - z) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk']
  rw [hsplit, div_pow, div_pow, one_pow]
  field_simp
  rw [neg_pow]
  ring

theorem xCoord_add_ne_zero {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ≠ 1) :
    xCoord n z + n ≠ 0 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  unfold xCoord
  rw [div_add' _ _ _ h2]
  refine div_ne_zero ?_ h2
  intro h
  apply hn'
  linear_combination h / 2

theorem lamCoord_xCoord {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ≠ 1) :
    lamCoord n (xCoord n z) = z := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have h3 := xCoord_add_ne_zero hn hz
  unfold lamCoord
  rw [div_eq_iff h3]
  unfold xCoord
  field_simp
  ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric

theorem exp_le_one_add {y : ℝ} (hy : |y| ≤ 1 / 2) : Real.exp (y - 2 * y ^ 2) ≤ 1 + y := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg]; linarith) 1
  simp only [range_one, sum_singleton, zero_add, pow_one, Nat.cast_zero, div_one,
    sub_neg_eq_add, abs_neg] at h
  have hpos : 0 < 1 + y := by have := neg_abs_le y; linarith
  have h2 : |y| ^ 2 / (1 - |y|) ≤ 2 * y ^ 2 := by
    rw [div_le_iff₀ (by linarith), sq_abs]
    nlinarith [sq_nonneg y, abs_nonneg y]
  have h3 : y - 2 * y ^ 2 ≤ Real.log (1 + y) := by
    have h' := (abs_le.mp (h.trans h2)).1
    linarith
  calc Real.exp (y - 2 * y ^ 2) ≤ Real.exp (Real.log (1 + y)) := Real.exp_le_exp.mpr h3
    _ = 1 + y := Real.exp_log hpos

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem sq_norm_eq_re_im (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- The parallelogram identity `eq:parallelogram-identity` at any `z ≠ 1`. -/
theorem parallelogram_identity {n : ℕ} (hn : 0 < n) {z : ℂ} (hz1 : z ≠ 1) :
    ‖1 - z‖ ^ 2 * (1 + ‖xCoord n z‖ ^ 2 / (n : ℝ) ^ 2) = 2 * (1 + ‖z‖ ^ 2) := by
  have hz1' : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have hd : 0 < ‖1 - z‖ := norm_pos_iff.mpr hz1'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : ‖xCoord n z‖ = n * ‖1 + z‖ / ‖1 - z‖ := by
    rw [xCoord, norm_div, norm_mul, Complex.norm_natCast]
  rw [hx]
  field_simp
  rw [sq_norm_eq_re_im, sq_norm_eq_re_im, sq_norm_eq_re_im]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.add_re,
    Complex.add_im]
  ring

theorem norm_xCoord_neg_real {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖xCoord n (-(ρ : ℂ))‖ = n * |1 - ρ| / (1 + ρ) := by
  have h1 : (1 : ℂ) - -(ρ : ℂ) = ((1 + ρ : ℝ) : ℂ) := by push_cast; ring
  have h2 : (1 : ℂ) + -(ρ : ℂ) = ((1 - ρ : ℝ) : ℂ) := by push_cast; ring
  rw [xCoord, h1, h2, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by linarith : (0 : ℝ) < 1 + ρ)]

theorem circle_gaussian_aux {n ρ w : ℝ} (hn : 0 < n) (hρ : 0 < ρ) (hw : 0 < w) :
    w / (1 + ρ) ^ 2 = (n ^ 2 - n ^ 2 * (1 - ρ) ^ 2 / (1 + ρ) ^ 2) /
      (n ^ 2 - n ^ 2 * (1 - ρ) ^ 2 / (1 + ρ) ^ 2 +
        2 ^ 2 * n ^ 2 * (ρ * (1 + ρ) ^ 2 - ρ * w) / (w * (1 + ρ) ^ 2)) := by
  have h1 : (0 : ℝ) < 1 + ρ := by linarith
  have hnum : n ^ 2 - n ^ 2 * (1 - ρ) ^ 2 / (1 + ρ) ^ 2 = 4 * n ^ 2 * ρ / (1 + ρ) ^ 2 := by
    field_simp; ring
  have hden : n ^ 2 - n ^ 2 * (1 - ρ) ^ 2 / (1 + ρ) ^ 2 +
      2 ^ 2 * n ^ 2 * (ρ * (1 + ρ) ^ 2 - ρ * w) / (w * (1 + ρ) ^ 2) = 4 * n ^ 2 * ρ / w := by
    field_simp; ring
  rw [hden, hnum]
  field_simp

/-- Equations `eq:parallelogram-identity` and `eq:circle-gaussian` on the circle `|z| = ρ`. -/
theorem circle_identities {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ = ρ)
    (hz1 : z ≠ 1) :
    ‖1 - z‖ ^ 2 * (1 + ‖xCoord n z‖ ^ 2 / (n : ℝ) ^ 2) = 2 * (1 + ρ ^ 2) ∧
      ‖1 - z‖ ^ 2 / (1 + ρ) ^ 2 =
        ((n : ℝ) ^ 2 - ‖xCoord n (-ρ)‖ ^ 2) /
          ((n : ℝ) ^ 2 - ‖xCoord n (-ρ)‖ ^ 2 + ‖xCoord n z - xCoord n (-ρ)‖ ^ 2) := by
  refine ⟨hz ▸ parallelogram_identity hn hz1, ?_⟩
  have hz1' : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have hd : 0 < ‖1 - z‖ := norm_pos_iff.mpr hz1'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ1 : (1 + (ρ : ℂ)) ≠ 0 := by
    have : (1 + (ρ : ℂ)) = ((1 + ρ : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by linarith : (1 + ρ) ≠ 0)
  have hdiff : xCoord n z - xCoord n (-ρ) = 2 * n * (z + ρ) / ((1 - z) * (1 + ρ)) := by
    rw [xCoord, xCoord]
    have : (1 : ℂ) - -(ρ : ℂ) = 1 + ρ := by ring
    rw [this]
    field_simp
    ring
  have hre : z.re ^ 2 + z.im ^ 2 = ρ ^ 2 := by rw [← sq_norm_eq_re_im, hz]
  rw [hdiff, norm_xCoord_neg_real hρ.le, norm_div, norm_mul, norm_mul, norm_mul,
    Complex.norm_natCast, Complex.norm_two]
  have hρ1' : ‖1 + (ρ : ℂ)‖ = 1 + ρ := by
    have : (1 + (ρ : ℂ)) = ((1 + ρ : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [hρ1']
  have hzr : ‖z + ρ‖ ^ 2 = ρ * (1 + ρ) ^ 2 - ρ * ‖1 - z‖ ^ 2 := by
    rw [sq_norm_eq_re_im, sq_norm_eq_re_im]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (1 + ρ) * hre
  have h1ρ : (0 : ℝ) < 1 + ρ := by linarith
  simp only [div_pow, mul_pow, sq_abs]
  rw [hzr]
  exact circle_gaussian_aux hn' hρ (by positivity)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric

theorem exp_half_le_one_add {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 4) :
    Real.exp (a / 2) ≤ 1 + a := by
  have h := exp_le_one_add (y := a) (by rw [abs_of_nonneg h0]; linarith)
  exact (Real.exp_le_exp.mpr (by nlinarith)).trans h

theorem exp_le_sqrt_one_add_pow {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 4) (n : ℕ) :
    Real.exp (n * a / 4) ≤ Real.sqrt (1 + a) ^ n := by
  have h : Real.exp (a / 4) ≤ Real.sqrt (1 + a) := by
    rw [Real.le_sqrt (Real.exp_pos _).le (by linarith), ← Real.exp_nat_mul]
    push_cast
    rw [show (2 : ℝ) * (a / 4) = a / 2 by ring]
    exact exp_half_le_one_add h0 h1
  rw [show (n : ℝ) * a / 4 = n * (a / 4) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h n

/-- The middle region of a circle: if `x(z)` is at distance at least `s` from the coordinate of
`-ρ`, then `|1 - z|^n ≤ (1+ρ)^n e^{-s²/(4n)}`. -/
theorem norm_one_sub_pow_le_middle {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1)
    {z : ℂ} (hz : ‖z‖ = ρ) {s : ℝ} (hs0 : 0 ≤ s) (hsn : s ≤ n / 2)
    (hx : s ≤ ‖xCoord n z - xCoord n (-ρ)‖) (hx0 : ‖xCoord n (-ρ)‖ < n) :
    ‖1 - z‖ ^ n ≤ (1 + ρ) ^ n * Real.exp (-(s ^ 2 / (4 * n))) := by
  have hz1 : z ≠ 1 := fun h ↦ hρ1 (by rw [← hz, h, norm_one])
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hid := (circle_identities hn hρ hz hz1).2
  set a := ‖xCoord n (-ρ)‖ with ha
  set d := ‖xCoord n z - xCoord n (-ρ)‖ with hd
  have hna : 0 < (n : ℝ) ^ 2 - a ^ 2 := by
    have : a ^ 2 < (n : ℝ) ^ 2 := pow_lt_pow_left₀ hx0 (norm_nonneg _) two_ne_zero
    linarith
  have hratio : ‖1 - z‖ ^ 2 / (1 + ρ) ^ 2 ≤ 1 / (1 + s ^ 2 / (n : ℝ) ^ 2) := by
    rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]
    have hs2 : s ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hs0 hx 2
    have h1 : ((n : ℝ) ^ 2 - a ^ 2) * (s ^ 2 / (n : ℝ) ^ 2) ≤ d ^ 2 := by
      have : ((n : ℝ) ^ 2 - a ^ 2) * (s ^ 2 / (n : ℝ) ^ 2) ≤ s ^ 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg a, sq_nonneg s]
      linarith
    nlinarith
  have ha2 : s ^ 2 / (n : ℝ) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hpos : 0 < 1 + s ^ 2 / (n : ℝ) ^ 2 := by positivity
  have h1 : ‖1 - z‖ ≤ (1 + ρ) / Real.sqrt (1 + s ^ 2 / (n : ℝ) ^ 2) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hpos)]
    have h2 : (‖1 - z‖ * Real.sqrt (1 + s ^ 2 / (n : ℝ) ^ 2)) ^ 2 ≤ (1 + ρ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hpos.le]
      rw [div_le_div_iff₀ (by positivity) hpos] at hratio
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2
  have h3 := exp_le_sqrt_one_add_pow (by positivity) ha2 n
  calc ‖1 - z‖ ^ n ≤ ((1 + ρ) / Real.sqrt (1 + s ^ 2 / (n : ℝ) ^ 2)) ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) h1 n
    _ = (1 + ρ) ^ n / Real.sqrt (1 + s ^ 2 / (n : ℝ) ^ 2) ^ n := by rw [div_pow]
    _ ≤ (1 + ρ) ^ n / Real.exp (n * (s ^ 2 / (n : ℝ) ^ 2) / 4) :=
        div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) h3
    _ = (1 + ρ) ^ n * Real.exp (-(s ^ 2 / (4 * n))) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]
        congr 2
        field_simp

/-- The far region of a circle, by Lemma `lem:monotone-weight`. -/
theorem norm_far_region_le {n D : ℕ} (hn : 0 < n) (P : ℂ[X]) (hP : P.natDegree ≤ D)
    {Γ X₀ : ℝ} (hX₀ : 0 < X₀) (hX₀n : X₀ ≤ n) (hD : (D : ℝ) ≤ X₀ ^ 2 / (2 * n))
    (hbound : ∀ x : ℂ, ‖x‖ ≤ X₀ → ‖P.eval x‖ ≤ Γ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1)
    {z : ℂ} (hz : ‖z‖ = ρ) (hfar : X₀ ≤ ‖xCoord n z‖) :
    ‖(1 - z) ^ n * P.eval (xCoord n z)‖ ≤
      Γ * (1 + ρ) ^ n * (Real.sqrt (1 + ‖xCoord n (-ρ)‖ ^ 2 / (n : ℝ) ^ 2) /
        Real.sqrt (1 + X₀ ^ 2 / (n : ℝ) ^ 2)) ^ n := by
  have hz1 : z ≠ 1 := fun h ↦ hρ1 (by rw [← hz, h, norm_one])
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hΓ : 0 ≤ Γ := (norm_nonneg _).trans (hbound 0 (by simpa using hX₀.le))
  obtain ⟨h1, h2, -⟩ := monotone_weight hn P hP hX₀ hX₀n hD hbound
  have hW := h2 (Set.mem_Ici.mpr hX₀.le) (Set.mem_Ici.mpr (norm_nonneg _)) hfar
  have hW0 : monoWeight n D X₀ X₀ = (Real.sqrt (1 + X₀ ^ 2 / (n : ℝ) ^ 2) ^ n)⁻¹ := by
    rw [monoWeight, div_self hX₀.ne', max_self, one_pow, mul_one]
  -- `√(2(1+ρ²)) = (1+ρ) √(1 + a²/n²)` with `a = |x(-ρ)|`
  have hρ' : (-(ρ : ℂ)) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hpar := (circle_identities hn hρ (z := -(ρ : ℂ)) (by simp [abs_of_pos hρ]) hρ').1
  have hpar' : 2 * (1 + ‖z‖ ^ 2) = (1 + ρ) ^ 2 * (1 + ‖xCoord n (-ρ)‖ ^ 2 / (n : ℝ) ^ 2) := by
    rw [hz, ← hpar]
    congr 1
    rw [sub_neg_eq_add, show (1 : ℂ) + ρ = ((1 + ρ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hsq : Real.sqrt (2 * (1 + ‖z‖ ^ 2)) =
      (1 + ρ) * Real.sqrt (1 + ‖xCoord n (-ρ)‖ ^ 2 / (n : ℝ) ^ 2) := by
    rw [hpar', Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  refine (h1 z hz1).trans ?_
  rw [hsq, mul_pow, div_pow]
  have hpos : 0 < Real.sqrt (1 + X₀ ^ 2 / (n : ℝ) ^ 2) ^ n := by positivity
  calc Γ * ((1 + ρ) ^ n * Real.sqrt (1 + ‖xCoord n (-ρ)‖ ^ 2 / (n : ℝ) ^ 2) ^ n) *
        monoWeight n D X₀ ‖xCoord n z‖
      ≤ Γ * ((1 + ρ) ^ n * Real.sqrt (1 + ‖xCoord n (-ρ)‖ ^ 2 / (n : ℝ) ^ 2) ^ n) *
        monoWeight n D X₀ X₀ := mul_le_mul_of_nonneg_left hW (by positivity)
    _ = _ := by rw [hW0]; field_simp

/-- The ratio of the far region: `(√(1+κ²)/√(1+225κ²))^n ≤ e^{-50 n κ²}` for `κ ≤ 1/128`. -/
theorem far_ratio_le {n : ℕ} {k : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ 1 / 128) :
    (Real.sqrt (1 + k ^ 2) / Real.sqrt (1 + (15 * k) ^ 2)) ^ n ≤ Real.exp (-(50 * n * k ^ 2)) := by
  have hk2 : k ^ 2 ≤ 1 / 16384 := by nlinarith
  have h1 : (1 + k ^ 2) / (1 + (15 * k) ^ 2) ≤ 1 / (1 + 200 * k ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg k]
  have h2 : Real.sqrt (1 + k ^ 2) / Real.sqrt (1 + (15 * k) ^ 2) ≤
      1 / Real.sqrt (1 + 200 * k ^ 2) := by
    rw [← Real.sqrt_div' _ (by positivity), ← Real.sqrt_one, ← Real.sqrt_div' _ (by positivity),
      Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1
  have h3 := exp_le_sqrt_one_add_pow (a := 200 * k ^ 2) (by positivity) (by nlinarith) n
  calc (Real.sqrt (1 + k ^ 2) / Real.sqrt (1 + (15 * k) ^ 2)) ^ n
      ≤ (1 / Real.sqrt (1 + 200 * k ^ 2)) ^ n := pow_le_pow_left₀ (by positivity) h2 n
    _ = 1 / Real.sqrt (1 + 200 * k ^ 2) ^ n := by rw [div_pow, one_pow]
    _ ≤ 1 / Real.exp (n * (200 * k ^ 2) / 4) := div_le_div_of_nonneg_left (by norm_num)
          (Real.exp_pos _) h3
    _ = Real.exp (-(50 * n * k ^ 2)) := by rw [one_div, ← Real.exp_neg]; congr 1; ring

/-- The coordinates of `-q_t` and `-1/q_t` are `u` and `-u`, as real numbers. -/
theorem xCoord_neg_qt {n t : ℕ} (ht : 1 ≤ t) (h2t : 2 * t < n) :
    xCoord n (-(((t : ℝ) / (n - t) : ℝ) : ℂ)) = (((n - 2 * t : ℕ) : ℝ) : ℂ) ∧
      xCoord n (-((((t : ℝ) / (n - t))⁻¹ : ℝ) : ℂ)) = -(((n - 2 * t : ℕ) : ℝ) : ℂ) := by
  obtain ⟨-, -, h3, h4⟩ := saddle_point_bounds ht h2t
  have e : ((((t : ℝ) / (n - t) : ℝ) : ℂ)) = (t : ℂ) / (n - t) := by push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [e, h3]; norm_cast
  · rw [Complex.ofReal_inv, e, h4]; norm_cast

/-- Step 2: the generating polynomial of `γ^A - γ'` on the circle `|z| = q_t`. -/
theorem step2_circle__sol {n t : ℕ} (ht : 1 ≤ t) (h2t : 2 * t < n)
    (hu128 : ((n - 2 * t : ℕ) : ℝ) ≤ n / 128) {A H G : ℂ[X]} {f fA : ℂ[X]}
    (hf : binTransform n f = H) (hfA : binTransform n fA = G * H)
    {HA VH M0 ε ς : ℝ} {D : ℕ}
    (hA : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖A.eval z‖ ≤ HA) (hHA : 0 ≤ HA)
    (hH : ∀ x : ℂ, ‖x‖ ≤ 16 * ((n - 2 * t : ℕ) : ℝ) → ‖H.eval x‖ ≤ VH)
    (hGH : ∀ x : ℂ, ‖x‖ ≤ 15 * ((n - 2 * t : ℕ) : ℝ) → ‖(G * H).eval x‖ ≤ M0)
    (hM0 : HA * VH ≤ M0)
    (hT : ∀ x : ℂ, ‖x - ((n - 2 * t : ℕ) : ℝ)‖ ≤ ς →
      ‖A.eval (lamCoord n x) - G.eval x‖ ≤ ε)
    (hς0 : 0 ≤ ς) (hς : ς ≤ ((n - 2 * t : ℕ) : ℝ) / 8)
    (hdH : H.natDegree ≤ D) (hdGH : (G * H).natDegree ≤ D)
    (hD : (D : ℝ) ≤ (15 * ((n - 2 * t : ℕ) : ℝ)) ^ 2 / (2 * n)) (hu1 : 1 ≤ n - 2 * t) :
    ∀ z : ℂ, ‖z‖ = (t : ℝ) / (n - t) →
      ‖(A * testGF n f - testGF n fA).eval z‖ ≤ (1 + (t : ℝ) / (n - t)) ^ n *
        (ε * VH + 2 * M0 * (Real.exp (-(ς ^ 2 / (4 * n))) +
          Real.exp (-(50 * n * (((n - 2 * t : ℕ) : ℝ) / n) ^ 2)))) := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have htn : (t : ℝ) < n - t := by
    have : (2 * t : ℝ) < n := by exact_mod_cast h2t
    linarith
  set q : ℝ := (t : ℝ) / (n - t) with hq
  have hq0 : 0 < q := div_pos (by exact_mod_cast ht) (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).mpr htn
  set u : ℝ := ((n - 2 * t : ℕ) : ℝ) with hu
  have hu0 : 1 ≤ u := by rw [hu]; exact_mod_cast hu1
  have hxq := (xCoord_neg_qt ht h2t).1
  rw [← hq, ← hu] at hxq
  have hxqn : ‖xCoord n (-(q : ℂ))‖ = u := by
    rw [hxq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hVH : 0 ≤ VH := (norm_nonneg _).trans (hH 0 (by simp; linarith))
  have hM00 : 0 ≤ M0 := (norm_nonneg _).trans (hGH 0 (by simp; linarith))
  intro z hz
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz; linarith
  have hzle : ‖z‖ ≤ 1 := by linarith
  set x := xCoord n z with hx
  have heval : (A * testGF n f - testGF n fA).eval z =
      (1 - z) ^ n * ((A.eval (lamCoord n x) - G.eval x) * H.eval x) := by
    rw [eval_sub, eval_mul, testGF_eval hn _ hz1, testGF_eval hn _ hz1, hf, hfA, eval_mul,
      hx, lamCoord_xCoord hn hz1]
    ring
  rw [heval]
  have hpow : ‖1 - z‖ ^ n ≤ (1 + q) ^ n := by
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) n
    rw [norm_one, hz]
  have hE1 : 0 ≤ Real.exp (-(ς ^ 2 / (4 * n))) := (Real.exp_pos _).le
  have hE2 : 0 ≤ Real.exp (-(50 * n * (u / n) ^ 2)) := (Real.exp_pos _).le
  have h1q : 0 ≤ (1 + q) ^ n := by positivity
  by_cases hnear : ‖x - u‖ ≤ ς
  · -- near `u`: the Taylor remainder
    have hxl : ‖x‖ ≤ 16 * u := by
      have := norm_le_norm_add_norm_sub' x (u : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
      linarith
    rw [norm_mul, norm_mul, norm_pow]
    calc ‖1 - z‖ ^ n * (‖A.eval (lamCoord n x) - G.eval x‖ * ‖H.eval x‖)
        ≤ (1 + q) ^ n * (ε * VH) :=
          mul_le_mul hpow (mul_le_mul (hT x hnear) (hH x hxl) (norm_nonneg _)
            ((norm_nonneg _).trans (hT x hnear))) (by positivity) h1q
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ h1q
          have : 0 ≤ 2 * M0 * (Real.exp (-(ς ^ 2 / (4 * n))) +
              Real.exp (-(50 * n * (u / n) ^ 2))) := by positivity
          linarith
  push Not at hnear
  have hsplit : ‖(A.eval (lamCoord n x) - G.eval x) * H.eval x‖ ≤
      ‖A.eval (lamCoord n x)‖ * ‖H.eval x‖ + ‖(G * H).eval x‖ := by
    rw [eval_mul, sub_mul, ← norm_mul]; exact norm_sub_le _ _
  have hAz : ‖A.eval (lamCoord n x)‖ ≤ HA := by
    rw [hx, lamCoord_xCoord hn hz1]; exact hA z hzle
  by_cases hmid : ‖x‖ ≤ 15 * u
  · -- the middle region
    have hmd := norm_one_sub_pow_le_middle hn hq0 hq1.ne hz hς0 (by
      have : u ≤ n := by linarith
      linarith) (by rw [hxq]; exact hnear.le) (by rw [hxqn]; linarith)
    have hb : ‖(A.eval (lamCoord n x) - G.eval x) * H.eval x‖ ≤ 2 * M0 := by
      refine hsplit.trans ?_
      have h1 : ‖A.eval (lamCoord n x)‖ * ‖H.eval x‖ ≤ HA * VH :=
        mul_le_mul hAz (hH x (by linarith)) (norm_nonneg _) hHA
      linarith [hGH x hmid]
    rw [norm_mul, norm_pow]
    calc ‖1 - z‖ ^ n * ‖(A.eval (lamCoord n x) - G.eval x) * H.eval x‖
        ≤ ((1 + q) ^ n * Real.exp (-(ς ^ 2 / (4 * n)))) * (2 * M0) :=
          mul_le_mul hmd hb (norm_nonneg _) (by positivity)
      _ ≤ _ := by
          have : 0 ≤ ε * VH := by
            have := (norm_nonneg _).trans
              (hT u (by simp only [sub_self, norm_zero]; exact hς0))
            positivity
          linarith [mul_nonneg h1q (mul_nonneg hM00 hE2), mul_nonneg h1q this]
  · -- the far region
    push Not at hmid
    have hX0 : 0 < 15 * u := by linarith
    have hX0n : 15 * u ≤ n := by linarith
    have hratio := far_ratio_le (n := n) (k := u / n) (by positivity)
      (by rw [div_le_iff₀ hn']; linarith)
    have hfr1 := norm_far_region_le hn H hdH hX0 hX0n hD
      (fun x hx ↦ hH x (by linarith)) hq0 hq1.ne hz hmid.le
    have hfr2 := norm_far_region_le hn (G * H) hdGH hX0 hX0n hD hGH hq0 hq1.ne hz hmid.le
    rw [hxqn] at hfr1 hfr2
    have hr : (Real.sqrt (1 + u ^ 2 / (n : ℝ) ^ 2) / Real.sqrt (1 + (15 * u) ^ 2 / (n : ℝ) ^ 2)) ^ n
        ≤ Real.exp (-(50 * n * (u / n) ^ 2)) := by
      convert hratio using 3 <;> ring_nf
    have e : (1 - z) ^ n * ((A.eval (lamCoord n x) - G.eval x) * H.eval x) =
        A.eval (lamCoord n x) * ((1 - z) ^ n * H.eval x) - (1 - z) ^ n * (G * H).eval x := by
      rw [eval_mul]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have hr0 : 0 ≤ (Real.sqrt (1 + u ^ 2 / (n : ℝ) ^ 2) /
        Real.sqrt (1 + (15 * u) ^ 2 / (n : ℝ) ^ 2)) ^ n := by positivity
    calc ‖A.eval (lamCoord n x)‖ * ‖(1 - z) ^ n * H.eval x‖ + ‖(1 - z) ^ n * (G * H).eval x‖
        ≤ HA * (VH * (1 + q) ^ n * Real.exp (-(50 * n * (u / n) ^ 2))) +
            M0 * (1 + q) ^ n * Real.exp (-(50 * n * (u / n) ^ 2)) := by
          refine add_le_add (mul_le_mul hAz (hfr1.trans ?_) (norm_nonneg _) hHA)
            (hfr2.trans ?_)
          · exact mul_le_mul_of_nonneg_left hr (by positivity)
          · exact mul_le_mul_of_nonneg_left hr (by positivity)
      _ ≤ (1 + q) ^ n * (2 * M0 * Real.exp (-(50 * n * (u / n) ^ 2))) := by
          linarith [mul_le_mul_of_nonneg_right hM0 (mul_nonneg h1q hE2)]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ h1q
          have : 0 ≤ ε * VH := by
            have := (norm_nonneg _).trans
              (hT u (by simp only [sub_self, norm_zero]; exact hς0))
            positivity
          linarith [mul_nonneg hM00 hE1]

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.step2_circle__sol := @SymBoolFunc.step2_circle__sol
