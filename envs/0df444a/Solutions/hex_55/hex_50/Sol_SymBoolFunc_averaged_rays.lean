-- Prove2me | solution 1 for SymBoolFunc.averaged_rays
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:05.634556+00:00
-- url     : https://prove2.me/submissions/82fc2c5c-f77b-4b7b-953a-c5fd5ab2eefe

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
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays

section

theorem sum_le_tsum {α ι : Type*} [AddCommMonoid α] [CompleteLattice α] [CanonicallyOrderedAdd α]
    [TopologicalSpace α] [SupConvergenceClass α] [IsOrderedAddMonoid α] [OrderClosedTopology α]
    {f : ι → α} (s : Finset ι) : ∑ x ∈ s, f x ≤ ∑' x, f x :=
  Summable.sum_le_tsum s (fun _ _ ↦ zero_le)
    ⟨_, tendsto_atTop_iSup fun _ _ ↦ Finset.sum_le_sum_of_subset⟩

end

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem abs_arg_exp_mul_I_le (θ : ℝ) : |Complex.arg (Complex.exp (θ * Complex.I))| ≤ |θ| := by
  by_cases h1 : -π < θ ∧ θ ≤ π
  · rw [Complex.arg_exp_mul_I, (toIocMod_eq_self _).mpr ⟨h1.1, by linarith [h1.2]⟩]
  · refine (Complex.abs_arg_le_pi _).trans ?_
    rcases not_and_or.mp h1 with h | h
    · rw [abs_of_nonpos (by linarith [Real.pi_pos])]; linarith
    · rw [abs_of_pos (by linarith [Real.pi_pos])]; linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem sq_norm_eq_re_im (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset
open scoped ComplexConjugate Real

theorem angDist_le_abs (x : ℝ) : angDist x ≤ |x| := abs_arg_exp_mul_I_le x

theorem exp_arg_exp_mul_I (x : ℝ) :
    Complex.exp ((Complex.arg (Complex.exp (x * Complex.I)) : ℂ) * Complex.I) =
      Complex.exp (x * Complex.I) := by
  have h := Complex.norm_mul_exp_arg_mul_I (Complex.exp (x * Complex.I))
  rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at h
  exact h

theorem angDist_add_le (x y : ℝ) : angDist (x + y) ≤ angDist x + angDist y := by
  have h : Complex.exp (((x + y : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((Complex.arg (Complex.exp (x * Complex.I)) +
        Complex.arg (Complex.exp (y * Complex.I)) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add, exp_arg_exp_mul_I,
      exp_arg_exp_mul_I]
  unfold angDist
  rw [h]
  exact (abs_arg_exp_mul_I_le _).trans (abs_add_le _ _)

theorem angDist_neg (x : ℝ) : angDist (-x) = angDist x := by
  unfold angDist
  have h : Complex.exp (((-x : ℝ) : ℂ) * Complex.I) = conj (Complex.exp (x * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring_nf
  rw [h, Complex.arg_conj]
  split_ifs with h' <;> simp [h', abs_neg]

theorem angDist_sub_le (x y : ℝ) : angDist x - angDist y ≤ angDist (x - y) := by
  have := angDist_add_le (x - y) y
  rw [sub_add_cancel] at this
  linarith

theorem angDist_eq_abs {x : ℝ} (h1 : -π ≤ x) (h2 : x ≤ π) : angDist x = |x| := by
  rcases eq_or_lt_of_le h1 with h | h
  · subst h
    unfold angDist
    have : Complex.exp (((-π : ℝ) : ℂ) * Complex.I) = -1 := by
      push_cast
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [this, Complex.arg_neg_one, abs_neg]
  · unfold angDist
    rw [Complex.arg_exp_mul_I, (toIocMod_eq_self _).mpr ⟨h, by linarith⟩]

theorem angDist_sub_two_pi (x : ℝ) : angDist (x - 2 * π) = angDist x := by
  unfold angDist
  have : Complex.exp (((x - 2 * π : ℝ) : ℂ) * Complex.I) = Complex.exp (x * Complex.I) := by
    push_cast
    rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  rw [this]

theorem angDist_ge_min {x : ℝ} (h1 : -π ≤ x) (h2 : x ≤ 2 * π) :
    min |x| |x - 2 * π| ≤ angDist x := by
  rcases le_or_gt x π with h | h
  · rw [angDist_eq_abs h1 h]; exact min_le_left _ _
  · rw [← angDist_sub_two_pi, angDist_eq_abs (by linarith) (by linarith)]
    exact min_le_right _ _

theorem norm_sq_green_num (R : ℝ) (z b : ℂ) :
    ‖(R : ℂ) ^ 2 - conj b * z‖ ^ 2 =
      R ^ 2 * ‖z - b‖ ^ 2 + (R ^ 2 - ‖b‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2) := by
  have hR : (R : ℂ) ^ 2 = ((R ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hR, sq_norm_eq_re_im, sq_norm_eq_re_im, sq_norm_eq_re_im, sq_norm_eq_re_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem greenTerm_eq {R : ℝ} (hR : 0 < R) {z b : ℂ} (hzb : z ≠ b) :
    greenTerm R z b =
      Real.log (1 + (R ^ 2 - ‖b‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2) / (R ^ 2 * ‖z - b‖ ^ 2)) / 2 := by
  unfold greenTerm
  have hzb' : 0 < ‖z - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzb)
  have hw2 : ‖((R : ℂ) ^ 2 - conj b * z) / (R * (z - b))‖ ^ 2 =
      1 + (R ^ 2 - ‖b‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2) / (R ^ 2 * ‖z - b‖ ^ 2) := by
    rw [norm_div, div_pow, norm_sq_green_num, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR, mul_pow]
    field_simp
  rw [← hw2, Real.log_pow]
  push_cast
  ring

/-- `log(1+x) ≤ x`-type bounds for the Green term with numerator at most `M`. -/
theorem greenTerm_le {R : ℝ} (hR : 1 ≤ R) {z b : ℂ} (hzb : z ≠ b) {M : ℝ}
    (hN0 : 0 ≤ (R ^ 2 - ‖b‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2))
    (hNM : (R ^ 2 - ‖b‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2) ≤ M) :
    greenTerm R z b ≤ Real.log (1 + M / ‖z - b‖ ^ 2) / 2 ∧
      greenTerm R z b ≤ M / (2 * ‖z - b‖ ^ 2) := by
  have hzb' : 0 < ‖z - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzb)
  have hR0 : 0 < R := by linarith
  rw [greenTerm_eq hR0 hzb]
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hX : (R ^ 2 - ‖b‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2) / (R ^ 2 * ‖z - b‖ ^ 2) ≤ M / ‖z - b‖ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hM0 : 0 ≤ M := hN0.trans hNM
    have h1 : (R ^ 2 - ‖b‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2) * ‖z - b‖ ^ 2 ≤ M * ‖z - b‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hNM (by positivity)
    have h2 : M * ‖z - b‖ ^ 2 ≤ M * (R ^ 2 * ‖z - b‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hM0
      nlinarith [sq_nonneg ‖z - b‖]
    linarith
  have hX0 : 0 ≤ (R ^ 2 - ‖b‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2) / (R ^ 2 * ‖z - b‖ ^ 2) := by positivity
  have hlog : Real.log (1 + (R ^ 2 - ‖b‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2) / (R ^ 2 * ‖z - b‖ ^ 2)) ≤
      Real.log (1 + M / ‖z - b‖ ^ 2) :=
    Real.log_le_log (by linarith) (by linarith)
  refine ⟨by linarith, ?_⟩
  have h3 : Real.log (1 + M / ‖z - b‖ ^ 2) ≤ M / ‖z - b‖ ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + M / ‖z - b‖ ^ 2 by
      have : 0 ≤ M / ‖z - b‖ ^ 2 := le_trans hX0 hX
      linarith)
    linarith
  have : M / (2 * ‖z - b‖ ^ 2) = M / ‖z - b‖ ^ 2 / 2 := by ring
  rw [this]
  linarith

/-- `‖z - b‖² ≥ (‖z‖ - ‖b‖)² + (4/π²) ‖z‖ ‖b‖ arg(z/b)²`. -/
theorem norm_sub_sq_ge {z b : ℂ} (hz : z ≠ 0) (hb : b ≠ 0) :
    (‖z‖ - ‖b‖) ^ 2 + 4 / π ^ 2 * (‖z‖ * ‖b‖) * Complex.arg (z / b) ^ 2 ≤ ‖z - b‖ ^ 2 := by
  set w := z / b with hw
  have hw0 : w ≠ 0 := div_ne_zero hz hb
  have hzw : z = w * b := by rw [hw]; field_simp
  have hcos := Complex.cos_arg hw0
  have hle := Real.cos_le_one_sub_mul_cos_sq (Complex.abs_arg_le_pi w)
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hre : w.re = ‖w‖ * Real.cos (Complex.arg w) := by
    rw [hcos]; field_simp
  have hsub : ‖z - b‖ ^ 2 = ‖b‖ ^ 2 * (‖w‖ ^ 2 - 2 * w.re + 1) := by
    rw [hzw, show w * b - b = (w - 1) * b by ring, norm_mul, mul_pow, sq_norm_eq_re_im,
      sq_norm_eq_re_im (w := w)]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    ring
  have hzn : ‖z‖ = ‖w‖ * ‖b‖ := by rw [hzw, norm_mul]
  rw [hsub, hzn, hre]
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have key : 4 / π ^ 2 * ‖w‖ * Complex.arg w ^ 2 ≤ 2 * ‖w‖ * (1 - Real.cos (Complex.arg w)) := by
    have : 2 / π ^ 2 * Complex.arg w ^ 2 ≤ 1 - Real.cos (Complex.arg w) := by linarith
    calc 4 / π ^ 2 * ‖w‖ * Complex.arg w ^ 2 = 2 * ‖w‖ * (2 / π ^ 2 * Complex.arg w ^ 2) := by
          ring
      _ ≤ 2 * ‖w‖ * (1 - Real.cos (Complex.arg w)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
  nlinarith [sq_nonneg ‖b‖, mul_le_mul_of_nonneg_left key (sq_nonneg ‖b‖)]

theorem exp_sq (x : ℝ) : Real.exp x ^ 2 = Real.exp (2 * x) := by
  rw [← Real.exp_nat_mul]; norm_num

theorem norm_bounds_of_log {b : ℂ} (hb : b ≠ 0) {δ : ℝ} (h : |Real.log ‖b‖| ≤ δ) :
    Real.exp (-δ) ≤ ‖b‖ ∧ ‖b‖ ≤ Real.exp δ := by
  have hpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  obtain ⟨h1, h2⟩ := abs_le.mp h
  constructor
  · calc Real.exp (-δ) ≤ Real.exp (Real.log ‖b‖) := Real.exp_le_exp.mpr h1
      _ = ‖b‖ := Real.exp_log hpos
  · calc ‖b‖ = Real.exp (Real.log ‖b‖) := (Real.exp_log hpos).symm
      _ ≤ Real.exp δ := Real.exp_le_exp.mpr h2

theorem exp_le_one_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx)
  linarith [le_abs_self (Real.exp x - 1 - x)]

/-- The standing numerator bound `0 ≤ (R₀² - |b|²)(R₀² - |z|²) ≤ 49 τ²`. -/
theorem green_num_bounds {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 16) {b z : ℂ} (hb : b ≠ 0)
    (hlb : |Real.log ‖b‖| ≤ τ / 4) (hz1 : Real.exp (-τ) ≤ ‖z‖) (hz2 : ‖z‖ ≤ Real.exp τ) :
    0 ≤ (Real.exp (2 * τ) ^ 2 - ‖b‖ ^ 2) * (Real.exp (2 * τ) ^ 2 - ‖z‖ ^ 2) ∧
      (Real.exp (2 * τ) ^ 2 - ‖b‖ ^ 2) * (Real.exp (2 * τ) ^ 2 - ‖z‖ ^ 2) ≤ 49 * τ ^ 2 := by
  obtain ⟨hb1, hb2⟩ := norm_bounds_of_log hb hlb
  rw [exp_sq]
  have hb2' : ‖b‖ ^ 2 ≤ Real.exp (2 * (τ / 4)) := by
    rw [← exp_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hb2 2
  have hb1' : Real.exp (2 * -(τ / 4)) ≤ ‖b‖ ^ 2 := by
    rw [← exp_sq]; exact pow_le_pow_left₀ (Real.exp_pos _).le hb1 2
  have hz2' : ‖z‖ ^ 2 ≤ Real.exp (2 * τ) := by
    rw [← exp_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hz2 2
  have hz1' : Real.exp (2 * -τ) ≤ ‖z‖ ^ 2 := by
    rw [← exp_sq]; exact pow_le_pow_left₀ (Real.exp_pos _).le hz1 2
  have e1 : Real.exp (2 * (τ / 4)) ≤ Real.exp (2 * (2 * τ)) := Real.exp_le_exp.mpr (by linarith)
  have e2 : Real.exp (2 * τ) ≤ Real.exp (2 * (2 * τ)) := Real.exp_le_exp.mpr (by linarith)
  have e3 : Real.exp (2 * (2 * τ)) ≤ 1 + 4 * τ + (4 * τ) ^ 2 := by
    have := exp_le_one_add_sq (x := 4 * τ) (by linarith) (by linarith)
    rwa [show 2 * (2 * τ) = 4 * τ by ring]
  have e4 : 1 - τ / 2 ≤ Real.exp (2 * -(τ / 4)) := by
    have := Real.add_one_le_exp (2 * -(τ / 4)); linarith
  have e5 : 1 - 2 * τ ≤ Real.exp (2 * -τ) := by
    have := Real.add_one_le_exp (2 * -τ); linarith
  have h1 : 0 ≤ Real.exp (2 * (2 * τ)) - ‖b‖ ^ 2 := by linarith
  have h2 : 0 ≤ Real.exp (2 * (2 * τ)) - ‖z‖ ^ 2 := by linarith
  have h3 : Real.exp (2 * (2 * τ)) - ‖b‖ ^ 2 ≤ 7 * τ := by nlinarith
  have h4 : Real.exp (2 * (2 * τ)) - ‖z‖ ^ 2 ≤ 7 * τ := by nlinarith
  exact ⟨mul_nonneg h1 h2, by nlinarith⟩

theorem norm_mul_norm_ge {τ : ℝ} (hτ1 : τ ≤ 1 / 16) {b z : ℂ} (hb : b ≠ 0)
    (hlb : |Real.log ‖b‖| ≤ τ / 4) (hz1 : Real.exp (-τ) ≤ ‖z‖) : 9 / 10 ≤ ‖z‖ * ‖b‖ := by
  obtain ⟨hb1, -⟩ := norm_bounds_of_log hb hlb
  have h : Real.exp (-τ) * Real.exp (-(τ / 4)) ≤ ‖z‖ * ‖b‖ :=
    mul_le_mul hz1 hb1 (Real.exp_pos _).le (norm_nonneg _)
  rw [← Real.exp_add] at h
  have := Real.add_one_le_exp (-τ + -(τ / 4))
  linarith

theorem pi_sq_lt : π ^ 2 < 9.9225 := by
  have h := Real.pi_lt_d2
  have h0 := Real.pi_pos
  nlinarith

/-- `‖z - b‖² ≥ arg(z/b)²/3` in the annulus. -/
theorem norm_sub_sq_ge_arg {τ : ℝ} (hτ1 : τ ≤ 1 / 16) {b z : ℂ} (hb : b ≠ 0) (hz : z ≠ 0)
    (hlb : |Real.log ‖b‖| ≤ τ / 4) (hz1 : Real.exp (-τ) ≤ ‖z‖) :
    (‖z‖ - ‖b‖) ^ 2 + Complex.arg (z / b) ^ 2 / 3 ≤ ‖z - b‖ ^ 2 := by
  have h := norm_sub_sq_ge hz hb
  have hzb := norm_mul_norm_ge hτ1 hb hlb hz1
  have hπ := pi_sq_lt
  have hπ0 : 0 < π ^ 2 := by positivity
  have : 1 / 3 ≤ 4 / π ^ 2 * (‖z‖ * ‖b‖) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hπ0]; nlinarith
  nlinarith [sq_nonneg (Complex.arg (z / b))]

theorem log_148_le : Real.log 148 ≤ 6 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc (148 : ℝ) ≤ 2.7182818283 ^ 6 := by norm_num
    _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) h.le 6

/-- The near-pole majorant `g ≤ 3 + log⁺(τ/θ)`. -/
theorem greenTerm_le_near {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 16) {b z : ℂ} (hb : b ≠ 0)
    (hlb : |Real.log ‖b‖| ≤ τ / 4) (hz1 : Real.exp (-τ) ≤ ‖z‖) (hz2 : ‖z‖ ≤ Real.exp τ)
    (hθ : 0 < |Complex.arg (z / b)|) :
    greenTerm (Real.exp (2 * τ)) z b ≤ 3 + max 0 (Real.log (τ / |Complex.arg (z / b)|)) := by
  have hz : z ≠ 0 := by rintro rfl; simp at hθ
  have hzb : z ≠ b := by rintro rfl; simp [div_self hz] at hθ
  have hR : 1 ≤ Real.exp (2 * τ) := Real.one_le_exp (by linarith)
  obtain ⟨hN0, hNM⟩ := green_num_bounds hτ hτ1 hb hlb hz1 hz2
  have hg := (greenTerm_le hR hzb hN0 hNM).1
  have hlow := norm_sub_sq_ge_arg hτ1 hb hz hlb hz1
  set θ := |Complex.arg (z / b)| with hθdef
  have hθ2 : θ ^ 2 = Complex.arg (z / b) ^ 2 := sq_abs _
  have hzb' : 0 < ‖z - b‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzb)) 2
  have h1 : 49 * τ ^ 2 / ‖z - b‖ ^ 2 ≤ 147 * τ ^ 2 / θ ^ 2 := by
    rw [div_le_div_iff₀ hzb' (pow_pos hθ 2)]
    nlinarith [sq_nonneg (‖z‖ - ‖b‖), sq_nonneg τ]
  have hlog1 : Real.log (1 + 49 * τ ^ 2 / ‖z - b‖ ^ 2) ≤ Real.log (1 + 147 * τ ^ 2 / θ ^ 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl148 := log_148_le
  rcases le_or_gt τ θ with h | h
  · have h2 : 147 * τ ^ 2 / θ ^ 2 ≤ 147 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have : Real.log (1 + 147 * τ ^ 2 / θ ^ 2) ≤ Real.log 148 :=
      Real.log_le_log (by positivity) (by linarith)
    have hm := le_max_left 0 (Real.log (τ / θ))
    linarith
  · have h2 : 1 + 147 * τ ^ 2 / θ ^ 2 ≤ 148 * (τ / θ) ^ 2 := by
      rw [div_pow, mul_div_assoc']
      rw [le_div_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
      nlinarith
    have h3 : Real.log (1 + 147 * τ ^ 2 / θ ^ 2) ≤ Real.log 148 + 2 * Real.log (τ / θ) := by
      calc Real.log (1 + 147 * τ ^ 2 / θ ^ 2) ≤ Real.log (148 * (τ / θ) ^ 2) :=
            Real.log_le_log (by positivity) h2
        _ = Real.log 148 + 2 * Real.log (τ / θ) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    have hm := le_max_right 0 (Real.log (τ / θ))
    linarith

/-- The far-pole majorant `g ≤ 74 τ²/θ²`. -/
theorem greenTerm_le_far {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 16) {b z : ℂ} (hb : b ≠ 0)
    (hlb : |Real.log ‖b‖| ≤ τ / 4) (hz1 : Real.exp (-τ) ≤ ‖z‖) (hz2 : ‖z‖ ≤ Real.exp τ)
    (hθ : 0 < |Complex.arg (z / b)|) :
    greenTerm (Real.exp (2 * τ)) z b ≤ 74 * τ ^ 2 / |Complex.arg (z / b)| ^ 2 := by
  have hz : z ≠ 0 := by rintro rfl; simp at hθ
  have hzb : z ≠ b := by rintro rfl; simp [div_self hz] at hθ
  have hR : 1 ≤ Real.exp (2 * τ) := Real.one_le_exp (by linarith)
  obtain ⟨hN0, hNM⟩ := green_num_bounds hτ hτ1 hb hlb hz1 hz2
  have hg := (greenTerm_le hR hzb hN0 hNM).2
  have hlow := norm_sub_sq_ge_arg hτ1 hb hz hlb hz1
  rw [sq_abs]
  have hθ2 : 0 < Complex.arg (z / b) ^ 2 := by rw [← sq_abs]; exact pow_pos hθ 2
  have hzb' : 0 < ‖z - b‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzb)) 2
  refine hg.trans ?_
  rw [div_le_div_iff₀ (by positivity) hθ2]
  nlinarith [sq_nonneg (‖z‖ - ‖b‖), sq_nonneg τ, mul_pos hθ2 (sq_pos_of_pos hτ)]

/-- On the circles `|z| = e^{±τ}`: `g ≤ 98 τ²/(τ² + θ²)`. -/
theorem greenTerm_le_circle {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 16) {b z : ℂ} (hb : b ≠ 0)
    (hlb : |Real.log ‖b‖| ≤ τ / 4) (hz : ‖z‖ = Real.exp τ ∨ ‖z‖ = Real.exp (-τ)) :
    greenTerm (Real.exp (2 * τ)) z b ≤
      98 * τ ^ 2 / (τ ^ 2 + Complex.arg (z / b) ^ 2) := by
  obtain ⟨hb1, hb2⟩ := norm_bounds_of_log hb hlb
  have hz1 : Real.exp (-τ) ≤ ‖z‖ := by
    rcases hz with h | h
    · rw [h]; exact Real.exp_le_exp.mpr (by linarith)
    · rw [h]
  have hz2 : ‖z‖ ≤ Real.exp τ := by
    rcases hz with h | h
    · rw [h]
    · rw [h]; exact Real.exp_le_exp.mpr (by linarith)
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz1; linarith [Real.exp_pos (-τ)]
  -- radial separation
  have hrad : τ ^ 2 / 4 ≤ (‖z‖ - ‖b‖) ^ 2 := by
    have e34 : 1 + 3 * τ / 4 ≤ Real.exp (3 * τ / 4) := by
      have := Real.add_one_le_exp (3 * τ / 4); linarith
    rcases hz with h | h
    · have hsplit : Real.exp τ = Real.exp (τ / 4) * Real.exp (3 * τ / 4) := by
        rw [← Real.exp_add]; ring_nf
      have h14 : 1 ≤ Real.exp (τ / 4) := Real.one_le_exp (by linarith)
      have : τ / 2 ≤ ‖z‖ - ‖b‖ := by rw [h, hsplit]; nlinarith
      nlinarith
    · have hsplit : Real.exp (-(τ / 4)) = Real.exp (-τ) * Real.exp (3 * τ / 4) := by
        rw [← Real.exp_add]; ring_nf
      have h1 : 1 - τ ≤ Real.exp (-τ) := by have := Real.add_one_le_exp (-τ); linarith
      have : τ / 2 ≤ ‖b‖ - ‖z‖ := by
        rw [h]
        have : Real.exp (-τ) * (3 * τ / 4) ≤ Real.exp (-(τ / 4)) - Real.exp (-τ) := by
          rw [hsplit]; nlinarith [Real.exp_pos (-τ)]
        nlinarith
      nlinarith
  have hlow := norm_sub_sq_ge_arg hτ1 hb hz0 hlb hz1
  have hzb' : 0 < ‖z - b‖ ^ 2 := by nlinarith [sq_nonneg (Complex.arg (z / b))]
  have hzb : z ≠ b := by
    intro h; rw [h, sub_self, norm_zero] at hzb'; norm_num at hzb'
  have hR : 1 ≤ Real.exp (2 * τ) := Real.one_le_exp (by linarith)
  obtain ⟨hN0, hNM⟩ := green_num_bounds hτ hτ1 hb hlb hz1 hz2
  refine (greenTerm_le hR hzb hN0 hNM).2.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (Complex.arg (z / b)), sq_nonneg τ]

theorem dyadic_pointwise {τ q : ℝ} (hτ : 0 < τ) (K : ℕ)
    (hqK : q ≤ 2 ^ (K + 1) * τ) :
    τ ^ 2 / (τ ^ 2 + q ^ 2) ≤ (if q ≤ τ then 1 else 0) +
      ∑ k ∈ range (K + 1), (1 / 4 : ℝ) ^ k * (if q ≤ 2 ^ (k + 1) * τ then 1 else 0) := by
  have hle1 : τ ^ 2 / (τ ^ 2 + q ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hnn : ∀ k, 0 ≤ (1 / 4 : ℝ) ^ k * (if q ≤ 2 ^ (k + 1) * τ then 1 else 0) := by
    intro k; split_ifs <;> positivity
  have hI : (0 : ℝ) ≤ (if q ≤ τ then 1 else 0) := by split_ifs <;> norm_num
  induction K with
  | zero =>
    rw [sum_range_one, pow_zero, one_mul, ite_eq_left_iff.mpr fun h ↦ (h hqK).elim]
    linarith
  | succ K ih =>
    rcases le_or_gt q (2 ^ (K + 1) * τ) with h | h
    · have := ih h
      rw [sum_range_succ]
      linarith [hnn (K + 1)]
    · rw [sum_range_succ, ite_eq_left_iff.mpr fun h' ↦ (h' hqK).elim, mul_one]
      have hsum0 : 0 ≤ ∑ k ∈ range (K + 1),
          (1 / 4 : ℝ) ^ k * (if q ≤ 2 ^ (k + 1) * τ then 1 else 0) :=
        sum_nonneg fun k _ ↦ hnn k
      have hq4 : τ ^ 2 / (τ ^ 2 + q ^ 2) ≤ (1 / 4) ^ (K + 1) := by
        rw [div_le_iff₀ (by positivity)]
        have h2 : (2 : ℝ) ^ (K + 1) * τ < q := h
        have hp : (0 : ℝ) < 2 ^ (K + 1) := by positivity
        have h4 : ((2 : ℝ) ^ (K + 1)) ^ 2 * τ ^ 2 < q ^ 2 := by
          calc ((2 : ℝ) ^ (K + 1)) ^ 2 * τ ^ 2 = (2 ^ (K + 1) * τ) * (2 ^ (K + 1) * τ) := by ring
            _ < q * q := mul_self_lt_mul_self (by positivity) h2
            _ = q ^ 2 := by ring
        have h41 : (1 / 4 : ℝ) ^ (K + 1) * ((2 : ℝ) ^ (K + 1)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm (K + 1) 2, pow_mul, ← mul_pow]; norm_num
        have hp4 : (0 : ℝ) < (1 / 4) ^ (K + 1) := by positivity
        nlinarith
      linarith

theorem geom_partial_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ range n, r ^ k ≤ (1 - r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hr0 hr1]
  exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun k _ ↦ pow_nonneg hr0 k)

/-- `∑_i τ²/(τ² + q_i²) ≤ 5Aτ + 3B` when at most `Aσ + B` of the `q_i` are at most `σ`. -/
theorem dyadic_sum_le {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (hqπ : ∀ i, q i ≤ π) {τ A B : ℝ} (hτ : 0 < τ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcount : ∀ σ : ℝ, 0 < σ → ((univ.filter fun i ↦ q i ≤ σ).card : ℝ) ≤ A * σ + B) :
    ∑ i, τ ^ 2 / (τ ^ 2 + q i ^ 2) ≤ 5 * A * τ + 3 * B := by
  classical
  obtain ⟨K, hK⟩ : ∃ K : ℕ, π / τ < 2 ^ (K + 1) := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (π / τ) (one_lt_two : (1 : ℝ) < 2)
    exact ⟨K, hK.trans_le (pow_le_pow_right₀ one_le_two (Nat.le_succ K))⟩
  have hqK : ∀ i, q i ≤ 2 ^ (K + 1) * τ := fun i ↦ by
    have := (div_lt_iff₀ hτ).mp hK; linarith [hqπ i]
  have hgeom : ∀ k : ℕ, (1 / 4 : ℝ) ^ k * (A * (2 ^ (k + 1) * τ) + B) =
      2 * A * τ * (1 / 2) ^ k + B * (1 / 4) ^ k := by
    intro k
    have h : (1 / 4 : ℝ) ^ k * 2 ^ k = (1 / 2) ^ k := by rw [← mul_pow]; norm_num
    calc (1 / 4 : ℝ) ^ k * (A * (2 ^ (k + 1) * τ) + B)
        = 2 * A * τ * ((1 / 4) ^ k * 2 ^ k) + B * (1 / 4) ^ k := by ring
      _ = _ := by rw [h]
  have hs2 := geom_partial_le (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (K + 1)
  have hs4 := geom_partial_le (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (K + 1)
  norm_num at hs2 hs4
  calc ∑ i, τ ^ 2 / (τ ^ 2 + q i ^ 2)
      ≤ ∑ i, ((if q i ≤ τ then 1 else 0) + ∑ k ∈ range (K + 1),
          (1 / 4 : ℝ) ^ k * (if q i ≤ 2 ^ (k + 1) * τ then 1 else 0)) :=
        sum_le_sum fun i _ ↦ dyadic_pointwise hτ K (hqK i)
    _ = ((univ.filter fun i ↦ q i ≤ τ).card : ℝ) + ∑ k ∈ range (K + 1),
          (1 / 4 : ℝ) ^ k * ((univ.filter fun i ↦ q i ≤ 2 ^ (k + 1) * τ).card : ℝ) := by
        rw [sum_add_distrib, sum_comm, sum_boole]
        congr 1
        refine sum_congr rfl fun k _ ↦ ?_
        rw [← mul_sum, sum_boole]
    _ ≤ (A * τ + B) + ∑ k ∈ range (K + 1), (1 / 4 : ℝ) ^ k * (A * (2 ^ (k + 1) * τ) + B) := by
        refine add_le_add (hcount τ hτ) (sum_le_sum fun k _ ↦ ?_)
        exact mul_le_mul_of_nonneg_left (hcount _ (by positivity)) (by positivity)
    _ = (A * τ + B) + (2 * A * τ * ∑ k ∈ range (K + 1), (1 / 2 : ℝ) ^ k +
          B * ∑ k ∈ range (K + 1), (1 / 4 : ℝ) ^ k) := by
        rw [sum_congr rfl fun k _ ↦ hgeom k, sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 5 * A * τ + 3 * B := by
        have h1 : 2 * A * τ * ∑ k ∈ range (K + 1), (1 / 2 : ℝ) ^ k ≤ 2 * A * τ * 2 :=
          mul_le_mul_of_nonneg_left hs2 (by positivity)
        have h2 : B * ∑ k ∈ range (K + 1), (1 / 4 : ℝ) ^ k ≤ B * (4 / 3) :=
          mul_le_mul_of_nonneg_left hs4 hB
        nlinarith

open MeasureTheory

/-- The dyadic majorant `∑_k log 2 · 1[|α - c| < τ/2^k]` of `log⁺(τ/|α - c|)`. -/
noncomputable def dyadicLog (τ c α : ℝ) : ENNReal :=
  ∑' k : ℕ, (Set.Ioo (c - τ / 2 ^ k) (c + τ / 2 ^ k)).indicator
    (fun _ ↦ ENNReal.ofReal (Real.log 2)) α

theorem measurable_dyadicLog (τ c : ℝ) : Measurable (dyadicLog τ c) :=
  Measurable.tsum fun _ ↦ measurable_const.indicator measurableSet_Ioo

theorem lintegral_dyadicLog {τ : ℝ} (hτ : 0 < τ) (c : ℝ) :
    ∫⁻ α, dyadicLog τ c α = ENNReal.ofReal (4 * τ * Real.log 2) := by
  unfold dyadicLog
  rw [lintegral_tsum fun k ↦ (measurable_const.indicator measurableSet_Ioo).aemeasurable]
  simp_rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo]
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hterm : ∀ k : ℕ, ENNReal.ofReal (Real.log 2) *
      ENNReal.ofReal (c + τ / 2 ^ k - (c - τ / 2 ^ k)) =
      ENNReal.ofReal (2 * τ * Real.log 2) * ENNReal.ofReal (1 / 2) ^ k := by
    intro k
    rw [← ENNReal.ofReal_mul hl2, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [one_div_pow]
    field_simp
    ring
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h1 : (1 : ENNReal) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  rw [h1, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem dyadicLog_self {τ : ℝ} (hτ : 0 < τ) (c : ℝ) : dyadicLog τ c c = ⊤ := by
  unfold dyadicLog
  have : ∀ k : ℕ, (Set.Ioo (c - τ / 2 ^ k) (c + τ / 2 ^ k)).indicator
      (fun _ ↦ ENNReal.ofReal (Real.log 2)) c = ENNReal.ofReal (Real.log 2) := by
    intro k
    have hr : 0 < τ / 2 ^ k := by positivity
    exact Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩) _
  simp_rw [this]
  exact ENNReal.tsum_const_eq_top_of_ne_zero
    (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne'

theorem log_le_dyadicLog {τ c α : ℝ} (hτ : 0 < τ) (hα : α ≠ c) (hfin : dyadicLog τ c α ≠ ⊤) :
    max 0 (Real.log (τ / |α - c|)) ≤ (dyadicLog τ c α).toReal := by
  have hd : 0 < |α - c| := abs_pos.mpr (sub_ne_zero.mpr hα)
  refine max_le ENNReal.toReal_nonneg ?_
  have hex : ∃ N : ℕ, τ / 2 ^ N ≤ |α - c| := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (τ / |α - c|) (one_lt_two : (1 : ℝ) < 2)
    refine ⟨N, ?_⟩
    rw [div_lt_iff₀ hd] at hN
    rw [div_le_iff₀ (by positivity)]
    linarith
  classical
  set N := Nat.find hex with hNdef
  have hN : τ / 2 ^ N ≤ |α - c| := Nat.find_spec hex
  have hlt : ∀ k < N, |α - c| < τ / 2 ^ k := fun k hk ↦ lt_of_not_ge (Nat.find_min hex hk)
  have hlog : Real.log (τ / |α - c|) ≤ N * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hd]
    rw [div_le_iff₀ (by positivity)] at hN
    linarith
  have hsum : (N : ENNReal) * ENNReal.ofReal (Real.log 2) ≤ dyadicLog τ c α := by
    unfold dyadicLog
    calc (N : ENNReal) * ENNReal.ofReal (Real.log 2) =
          ∑ k ∈ range N, (Set.Ioo (c - τ / 2 ^ k) (c + τ / 2 ^ k)).indicator
            (fun _ ↦ ENNReal.ofReal (Real.log 2)) α := by
          rw [sum_congr rfl fun k hk ↦ Set.indicator_of_mem (by
            have := abs_lt.mp (hlt k (mem_range.mp hk))
            exact Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩) _]
          simp
      _ ≤ _ := sum_le_tsum _
  have := ENNReal.toReal_mono hfin hsum
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)] at this
  linarith

/-- An angle in `[a₀, a₀ + 4τ]` at which the logarithmic singularities at finitely many centres
are at most `log 2` each on average. -/
theorem exists_good_angle {ι : Type*} (s : Finset ι) (c : ι → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (a₀ : ℝ) :
    ∃ α ∈ Set.Icc a₀ (a₀ + 4 * τ), (∀ i ∈ s, α ≠ c i) ∧
      ∑ i ∈ s, max 0 (Real.log (τ / |α - c i|)) ≤ s.card * Real.log 2 := by
  set J := Set.Icc a₀ (a₀ + 4 * τ) with hJdef
  have hJ : volume J = ENNReal.ofReal (4 * τ) := by rw [Real.volume_Icc]; congr 1; ring
  have hJ0 : volume J ≠ 0 := by rw [hJ]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hJt : volume J ≠ ⊤ := by rw [hJ]; exact ENNReal.ofReal_ne_top
  set F : ℝ → ENNReal := fun α ↦ ∑ i ∈ s, dyadicLog τ (c i) α with hF
  have hFm : Measurable F := Finset.measurable_sum _ fun i _ ↦ measurable_dyadicLog τ (c i)
  obtain ⟨α, hαJ, hα⟩ := exists_le_setLAverage hJ0 hJt hFm.aemeasurable
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have havg : ⨍⁻ a in J, F a ∂volume ≤ s.card * ENNReal.ofReal (Real.log 2) := by
    rw [setLAverage_eq]
    calc (∫⁻ a in J, F a) / volume J ≤ (∫⁻ a, F a) / volume J := by
          gcongr; exact Measure.restrict_le_self
      _ = (s.card * ENNReal.ofReal (4 * τ * Real.log 2)) / ENNReal.ofReal (4 * τ) := by
          rw [hF, lintegral_finsetSum _ fun i _ ↦ measurable_dyadicLog τ (c i), hJ]
          simp [lintegral_dyadicLog hτ]
      _ = s.card * ENNReal.ofReal (Real.log 2) := by
          rw [mul_div_assoc]
          congr 1
          rw [show 4 * τ * Real.log 2 = Real.log 2 * (4 * τ) by ring,
            ENNReal.ofReal_mul hl2, mul_div_assoc,
            ENNReal.div_self (hJ ▸ hJ0) ENNReal.ofReal_ne_top, mul_one]
  have hFα : F α ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
      (hα.trans havg)
  have hfin : ∀ i ∈ s, dyadicLog τ (c i) α ≠ ⊤ := fun i hi ↦
    ne_top_of_le_ne_top hFα (single_le_sum (f := fun i ↦ dyadicLog τ (c i) α)
      (fun _ _ ↦ zero_le) hi)
  have hne : ∀ i ∈ s, α ≠ c i := by
    intro i hi h
    exact hfin i hi (h ▸ dyadicLog_self hτ (c i))
  refine ⟨α, hαJ, hne, ?_⟩
  calc ∑ i ∈ s, max 0 (Real.log (τ / |α - c i|))
      ≤ ∑ i ∈ s, (dyadicLog τ (c i) α).toReal :=
        sum_le_sum fun i hi ↦ log_le_dyadicLog hτ (hne i hi) (hfin i hi)
    _ = (F α).toReal := (ENNReal.toReal_sum hfin).symm
    _ ≤ (s.card * ENNReal.ofReal (Real.log 2)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
          (hα.trans havg)
    _ = s.card * Real.log 2 := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hl2]

theorem nonneg_of_linear_nonneg {A B : ℝ} (h : ∀ s : ℝ, 0 < s → 0 ≤ A * s + B) :
    0 ≤ A ∧ 0 ≤ B := by
  constructor
  · by_contra hA
    push Not at hA
    have h1 := h ((|B| + 1) / -A) (div_pos (by positivity) (by linarith))
    have hA0 : A ≠ 0 := hA.ne
    have e : A * ((|B| + 1) / -A) = -(|B| + 1) := by field_simp
    rw [e] at h1
    linarith [le_abs_self B]
  · by_contra hB
    push Not at hB
    have hs : 0 < -B / (2 * (|A| + 1)) := div_pos (by linarith) (by positivity)
    have h1 := h _ hs
    have e1 : A * (-B / (2 * (|A| + 1))) ≤ |A| * (-B / (2 * (|A| + 1))) :=
      mul_le_mul_of_nonneg_right (le_abs_self A) hs.le
    have e2 : |A| * (-B / (2 * (|A| + 1))) ≤ -B / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg A]
    linarith

theorem neg_exp_ray (ρ β : ℝ) :
    -Complex.exp (ρ + β * Complex.I) = -((Real.exp ρ : ℝ) : ℂ) * Complex.exp (β * Complex.I) := by
  rw [Complex.exp_add, Complex.ofReal_exp]; ring

theorem neg_eq_norm_mul_exp_arg (b : ℂ) :
    -b = (‖b‖ : ℂ) * Complex.exp (Complex.arg (-b) * Complex.I) := by
  have := Complex.norm_mul_exp_arg_mul_I (-b)
  rw [norm_neg] at this
  exact this.symm

theorem abs_arg_ray_div {r : ℝ} (hr : 0 < r) (β : ℝ) {b : ℂ} (hb : b ≠ 0) :
    |Complex.arg ((-(r : ℂ) * Complex.exp (β * Complex.I)) / b)| =
      angDist (β - Complex.arg (-b)) := by
  have hb' : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hb).ne'
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Complex.arg (-b) := ⟨_, rfl⟩
  rw [← hφ]
  have hrep : -b = (‖b‖ : ℂ) * Complex.exp (φ * Complex.I) := hφ ▸ neg_eq_norm_mul_exp_arg b
  have e : (-(r : ℂ) * Complex.exp (β * Complex.I)) / b =
      ((r / ‖b‖ : ℝ) : ℂ) * Complex.exp (((β - φ : ℝ) : ℂ) * Complex.I) := by
    rw [show (-(r : ℂ) * Complex.exp (β * Complex.I)) / b =
      (r * Complex.exp (β * Complex.I)) / (-b) by rw [neg_mul, neg_div, div_neg], hrep]
    push_cast
    rw [sub_mul, Complex.exp_sub]
    field_simp
  rw [e, Complex.arg_real_mul _ (by positivity)]
  rfl

theorem circDist_proj_neg_exp {b : ℂ} (hb : b ≠ 0) (β : ℝ) :
    circDist (b / ‖b‖) (-Complex.exp (β * Complex.I)) = angDist (β - Complex.arg (-b)) := by
  have hb' : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hb).ne'
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Complex.arg (-b) := ⟨_, rfl⟩
  rw [← hφ]
  have hrep : -b = (‖b‖ : ℂ) * Complex.exp (φ * Complex.I) := hφ ▸ neg_eq_norm_mul_exp_arg b
  have hproj : b / (‖b‖ : ℂ) = -Complex.exp (φ * Complex.I) := by
    rw [div_eq_iff hb']; linear_combination -hrep
  have e : b / ‖b‖ / -Complex.exp (β * Complex.I) =
      Complex.exp (((φ - β : ℝ) : ℂ) * Complex.I) := by
    rw [hproj, neg_div_neg_eq]
    push_cast
    rw [sub_mul, Complex.exp_sub]
  unfold circDist
  rw [e, show φ - β = -(β - φ) by ring]
  exact angDist_neg _

theorem logPlus_le_of_min {τ θ d d' : ℝ} (hτ : 0 < τ) (hd : 0 < d) (hd' : 0 < d')
    (hθ : min d d' ≤ θ) :
    max 0 (Real.log (τ / θ)) ≤ max 0 (Real.log (τ / d)) + max 0 (Real.log (τ / d')) := by
  have h0 := le_max_left 0 (Real.log (τ / d))
  have h0' := le_max_left 0 (Real.log (τ / d'))
  refine max_le (by linarith) ?_
  rcases min_choice d d' with h | h <;> rw [h] at hθ
  · have : Real.log (τ / θ) ≤ Real.log (τ / d) :=
      Real.log_le_log (by have := hd.trans_le hθ; positivity)
        (div_le_div_of_nonneg_left hτ.le hd hθ)
    linarith [le_max_right 0 (Real.log (τ / d))]
  · have : Real.log (τ / θ) ≤ Real.log (τ / d') :=
      Real.log_le_log (by have := hd'.trans_le hθ; positivity)
        (div_le_div_of_nonneg_left hτ.le hd' hθ)
    linarith [le_max_right 0 (Real.log (τ / d'))]

/-- The sum over one ray of `lem:averaged-rays`, split into near and far poles. -/
theorem ray_sum_bound {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 16) {N : ℕ} {b : Fin N → ℂ}
    (hb0 : ∀ j, b j ≠ 0) (hlb : ∀ j, |Real.log ‖b j‖| ≤ τ / 4) {z : ℂ}
    (hz1 : Real.exp (-τ) ≤ ‖z‖) (hz2 : ‖z‖ ≤ Real.exp τ) (q d d' : Fin N → ℝ)
    (Nn : Finset (Fin N)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hqπ : ∀ j, q j ≤ π)
    (hcount : ∀ σ : ℝ, 0 < σ → ((univ.filter fun j ↦ q j ≤ σ).card : ℝ) ≤ A * σ + B)
    (hNn : (Nn.card : ℝ) ≤ 8 * A * τ + B)
    (hfar : ∀ j ∉ Nn, 8 * τ < q j ∧ 3 / 4 * q j ≤ |Complex.arg (z / b j)|)
    (hnear : ∀ j ∈ Nn, 0 < d j ∧ 0 < d' j ∧ min (d j) (d' j) ≤ |Complex.arg (z / b j)|) :
    (∀ j, z ≠ b j) ∧
    ∑ j, greenTerm (Real.exp (2 * τ)) z (b j) ≤
      3 * (8 * A * τ + B) +
        ∑ j ∈ Nn, (max 0 (Real.log (τ / d j)) + max 0 (Real.log (τ / d' j))) +
          264 * (5 * A * τ + 3 * B) := by
  have hpos : ∀ j, 0 < |Complex.arg (z / b j)| := by
    intro j
    by_cases hj : j ∈ Nn
    · obtain ⟨h1, h2, h3⟩ := hnear j hj
      exact lt_of_lt_of_le (lt_min h1 h2) h3
    · obtain ⟨h1, h2⟩ := hfar j hj
      linarith
  refine ⟨fun j h ↦ ?_, ?_⟩
  · have := hpos j
    rw [h, div_self (hb0 j), Complex.arg_one, abs_zero] at this
    exact lt_irrefl _ this
  rw [← sum_add_sum_compl Nn]
  have hnearsum : ∑ j ∈ Nn, greenTerm (Real.exp (2 * τ)) z (b j) ≤
      ∑ j ∈ Nn, (3 + (max 0 (Real.log (τ / d j)) + max 0 (Real.log (τ / d' j)))) := by
    refine sum_le_sum fun j hj ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hnear j hj
    have := greenTerm_le_near hτ hτ1 (hb0 j) (hlb j) hz1 hz2 (hpos j)
    linarith [logPlus_le_of_min hτ h1 h2 h3]
  have hfarsum : ∑ j ∈ Nnᶜ, greenTerm (Real.exp (2 * τ)) z (b j) ≤
      ∑ j, 264 * (τ ^ 2 / (τ ^ 2 + q j ^ 2)) := by
    refine (sum_le_sum fun j hj ↦ ?_).trans
      (sum_le_univ_sum_of_nonneg fun j ↦ by positivity)
    obtain ⟨h1, h2⟩ := hfar j (mem_compl.mp hj)
    have hg := greenTerm_le_far hτ hτ1 (hb0 j) (hlb j) hz1 hz2 (hpos j)
    refine hg.trans ?_
    have hq0 : 0 < q j := by linarith
    have hθ0 := hpos j
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : 9 / 16 * q j ^ 2 ≤ |Complex.arg (z / b j)| ^ 2 := by nlinarith
    have hτq : τ ^ 2 ≤ q j ^ 2 / 64 := by nlinarith
    have h3 : 74 * (τ ^ 2 + q j ^ 2) ≤ 264 * |Complex.arg (z / b j)| ^ 2 := by nlinarith
    calc 74 * τ ^ 2 * (τ ^ 2 + q j ^ 2) = τ ^ 2 * (74 * (τ ^ 2 + q j ^ 2)) := by ring
      _ ≤ τ ^ 2 * (264 * |Complex.arg (z / b j)| ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg τ)
      _ = 264 * τ ^ 2 * |Complex.arg (z / b j)| ^ 2 := by ring
  have hdy := dyadic_sum_le q hqπ hτ hA hB hcount
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hnearsum
  rw [← mul_sum] at hfarsum
  nlinarith

theorem sum_two_le_product {N : ℕ} (P Q : Finset (Fin N)) (f : Fin N × Fin 4 → ℝ)
    (hf : ∀ p, 0 ≤ f p) :
    ∑ j ∈ P, (f (j, 0) + f (j, 1)) ≤ ∑ p ∈ (P ∪ Q) ×ˢ (univ : Finset (Fin 4)), f p := by
  rw [sum_product]
  calc ∑ j ∈ P, (f (j, 0) + f (j, 1)) ≤ ∑ j ∈ P, ∑ i : Fin 4, f (j, i) := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [Fin.sum_univ_four]
        linarith [hf (j, 2), hf (j, 3)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset_union_left
        fun j _ _ ↦ sum_nonneg fun i _ ↦ hf (j, i)

theorem sum_two_le_product' {N : ℕ} (P Q : Finset (Fin N)) (f : Fin N × Fin 4 → ℝ)
    (hf : ∀ p, 0 ≤ f p) :
    ∑ j ∈ Q, (f (j, 2) + f (j, 3)) ≤ ∑ p ∈ (P ∪ Q) ×ˢ (univ : Finset (Fin 4)), f p := by
  rw [sum_product]
  calc ∑ j ∈ Q, (f (j, 2) + f (j, 3)) ≤ ∑ j ∈ Q, ∑ i : Fin 4, f (j, i) := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [Fin.sum_univ_four]
        linarith [hf (j, 0), hf (j, 1)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset_union_right
        fun j _ _ ↦ sum_nonneg fun i _ ↦ hf (j, i)

/-- Lemma `lem:averaged-rays`. Let `0 < τ ≤ 1/16`, let `b_1, …, b_N` be nonzero with
`|log |b_j|| ≤ τ/4`, and suppose at most `As + B` of the `b_j/|b_j|` lie within angular distance
`s` of any point of `𝕋`. Put `R₀ = e^{2τ}` and `G(z) = ∑_j g(z, b_j)`. For every interval
`[a₀, a₀ + 4τ] ⊂ (0, π)` there is `α` in it such that `G(-e^{ρ ± iα}) ≤ C_G(Aτ + B)` for
`|ρ| ≤ τ`, and no `b_j` lies on these two rays. The same bound holds on `|z| = e^{±τ}`. -/
theorem averaged_rays__sol :
    ∃ CG : ℝ, 0 < CG ∧ ∀ (τ : ℝ), 0 < τ → τ ≤ 1 / 16 → ∀ (N : ℕ) (b : Fin N → ℂ),
      (∀ j, b j ≠ 0) → (∀ j, |Real.log ‖b j‖| ≤ τ / 4) → ∀ (A B : ℝ),
      (∀ x : ℂ, ‖x‖ = 1 → ∀ s : ℝ, 0 < s →
        ((Finset.univ.filter (fun j ↦ circDist (b j / ‖b j‖) x ≤ s)).card : ℝ) ≤ A * s + B) →
      ∀ a₀ : ℝ, 0 < a₀ → a₀ + 4 * τ < Real.pi →
      (∃ α ∈ Set.Icc a₀ (a₀ + 4 * τ), ∀ ρ : ℝ, |ρ| ≤ τ →
        (∑ j, greenTerm (Real.exp (2 * τ)) (-Complex.exp (ρ + α * Complex.I)) (b j) ≤
            CG * (A * τ + B) ∧
          ∑ j, greenTerm (Real.exp (2 * τ)) (-Complex.exp (ρ - α * Complex.I)) (b j) ≤
            CG * (A * τ + B)) ∧
          ∀ j, -Complex.exp (ρ + α * Complex.I) ≠ b j ∧
            -Complex.exp (ρ - α * Complex.I) ≠ b j) ∧
      ∀ z : ℂ, (‖z‖ = Real.exp τ ∨ ‖z‖ = Real.exp (-τ)) →
        ∑ j, greenTerm (Real.exp (2 * τ)) z (b j) ≤ CG * (A * τ + B) := by
  refine ⟨1500, by norm_num, ?_⟩
  intro τ hτ hτ1 N b hb0 hlb A B hcount a₀ ha₀ haπ
  have hx1 : ∀ β : ℝ, ‖-Complex.exp (β * Complex.I)‖ = 1 := fun β ↦ by
    rw [norm_neg, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨hA, hB⟩ : 0 ≤ A ∧ 0 ≤ B := nonneg_of_linear_nonneg fun s hs ↦
    (Nat.cast_nonneg _).trans (hcount _ (hx1 0) s hs)
  set φ : Fin N → ℝ := fun j ↦ Complex.arg (-b j) with hφ
  have hφ1 : ∀ j, -π < φ j := fun j ↦ Complex.neg_pi_lt_arg _
  have hφ2 : ∀ j, φ j ≤ π := fun j ↦ Complex.arg_le_pi _
  -- the circles
  have hcircle : ∀ z : ℂ, (‖z‖ = Real.exp τ ∨ ‖z‖ = Real.exp (-τ)) →
      ∑ j, greenTerm (Real.exp (2 * τ)) z (b j) ≤ 1500 * (A * τ + B) := by
    intro z hz
    have hzpos : 0 < ‖z‖ := by
      rcases hz with h | h <;> (rw [h]; exact Real.exp_pos _)
    obtain ⟨β, hβ⟩ : ∃ β, β = Complex.arg (-z) := ⟨_, rfl⟩
    have hzrep : z = -((‖z‖ : ℝ) : ℂ) * Complex.exp (β * Complex.I) := by
      have := neg_eq_norm_mul_exp_arg z
      rw [← hβ] at this
      linear_combination -this
    set q : Fin N → ℝ := fun j ↦ circDist (b j / ‖b j‖) (-Complex.exp (β * Complex.I)) with hq
    have hqarg : ∀ j, Complex.arg (z / b j) ^ 2 = q j ^ 2 := by
      intro j
      rw [← sq_abs]
      conv_lhs => rw [hzrep]
      rw [abs_arg_ray_div hzpos β (hb0 j), hq]
      simp only [circDist_proj_neg_exp (hb0 j)]
    have hsum := dyadic_sum_le q (fun j ↦ Complex.abs_arg_le_pi _) hτ hA hB
      (hcount _ (hx1 β))
    calc ∑ j, greenTerm (Real.exp (2 * τ)) z (b j)
        ≤ ∑ j, 98 * (τ ^ 2 / (τ ^ 2 + q j ^ 2)) := sum_le_sum fun j _ ↦ by
          have := greenTerm_le_circle hτ hτ1 (hb0 j) (hlb j) hz
          rw [hqarg j] at this
          rw [mul_div_assoc']
          exact this
      _ = 98 * ∑ j, τ ^ 2 / (τ ^ 2 + q j ^ 2) := by rw [mul_sum]
      _ ≤ 1500 * (A * τ + B) := by nlinarith
  -- the rays
  set mid := a₀ + 2 * τ with hmid
  set qp : Fin N → ℝ := fun j ↦ circDist (b j / ‖b j‖) (-Complex.exp (mid * Complex.I))
    with hqp_def
  set qm : Fin N → ℝ := fun j ↦ circDist (b j / ‖b j‖) (-Complex.exp ((-mid : ℝ) * Complex.I))
    with hqm_def
  have hqp : ∀ j, qp j = angDist (mid - φ j) := fun j ↦ circDist_proj_neg_exp (hb0 j) mid
  have hqm : ∀ j, qm j = angDist (-mid - φ j) := fun j ↦ circDist_proj_neg_exp (hb0 j) (-mid)
  set Np := univ.filter fun j ↦ qp j ≤ 8 * τ with hNp_def
  set Nm := univ.filter fun j ↦ qm j ≤ 8 * τ with hNm_def
  have hNp : (Np.card : ℝ) ≤ 8 * A * τ + B := by
    have := hcount _ (hx1 mid) (8 * τ) (by positivity); linarith
  have hNm : (Nm.card : ℝ) ≤ 8 * A * τ + B := by
    have := hcount _ (hx1 (-mid)) (8 * τ) (by positivity); linarith
  set c : Fin N × Fin 4 → ℝ := fun p ↦ ![φ p.1, φ p.1 + 2 * π, -φ p.1, 2 * π - φ p.1] p.2
    with hc
  set s := (Np ∪ Nm) ×ˢ (univ : Finset (Fin 4)) with hs
  obtain ⟨α, hαJ, hαc, hαsum⟩ := exists_good_angle s c hτ a₀
  have hscard : (s.card : ℝ) ≤ 4 * (16 * A * τ + 2 * B) := by
    rw [hs, card_product, card_univ, Fintype.card_fin]
    push_cast
    have h1 : ((Np ∪ Nm).card : ℝ) ≤ Np.card + Nm.card := by exact_mod_cast card_union_le Np Nm
    nlinarith
  have hl2 := Real.log_two_lt_d9
  have hl20 := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
  have hS : ∑ p ∈ s, max 0 (Real.log (τ / |α - c p|)) ≤ 45 * A * τ + 6 * B := by
    have : (s.card : ℝ) * Real.log 2 ≤ 4 * (16 * A * τ + 2 * B) * 0.7 :=
      mul_le_mul hscard (by linarith) hl20 (by positivity)
    linarith
  have hfnn : ∀ p, 0 ≤ max 0 (Real.log (τ / |α - c p|)) := fun p ↦ le_max_left _ _
  have hα0 : 0 < α := by linarith [hαJ.1]
  have hαπ : α < π := by linarith [hαJ.2]
  have hαmid : angDist (mid - α) ≤ 2 * τ :=
    (angDist_le_abs _).trans (by rw [abs_le]; constructor <;> linarith [hαJ.1, hαJ.2])
  have hne : ∀ j i, j ∈ Np ∪ Nm → α ≠ c (j, i) := fun j i hj ↦
    hαc (j, i) (mem_product.mpr ⟨hj, mem_univ _⟩)
  refine ⟨⟨α, hαJ, fun ρ hρ ↦ ?_⟩, hcircle⟩
  have hρ1 : Real.exp (-τ) ≤ Real.exp ρ := Real.exp_le_exp.mpr (by linarith [neg_abs_le ρ])
  have hρ2 : Real.exp ρ ≤ Real.exp τ := Real.exp_le_exp.mpr (by linarith [le_abs_self ρ])
  have hzp : ‖-Complex.exp (ρ + α * Complex.I)‖ = Real.exp ρ := by
    rw [neg_exp_ray, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos ρ), Complex.norm_exp_ofReal_mul_I, mul_one]
  have hzm' : (ρ : ℂ) - α * Complex.I = ρ + ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hzm : ‖-Complex.exp (ρ - α * Complex.I)‖ = Real.exp ρ := by
    rw [hzm', neg_exp_ray, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos ρ), Complex.norm_exp_ofReal_mul_I, mul_one]
  have hθp : ∀ j, |Complex.arg (-Complex.exp (ρ + α * Complex.I) / b j)| = angDist (α - φ j) := by
    intro j; rw [neg_exp_ray, abs_arg_ray_div (Real.exp_pos ρ) α (hb0 j)]
  have hθm : ∀ j, |Complex.arg (-Complex.exp (ρ - α * Complex.I) / b j)| =
      angDist (α + φ j) := by
    intro j
    rw [hzm', neg_exp_ray, abs_arg_ray_div (Real.exp_pos ρ) (-α) (hb0 j),
      show -α - Complex.arg (-b j) = -(α + φ j) by simp only [hφ]; ring, angDist_neg]
  -- the `+` ray
  obtain ⟨hnep, hsump⟩ := ray_sum_bound hτ hτ1 hb0 hlb (hzp ▸ hρ1) (hzp ▸ hρ2) qp
    (fun j ↦ |α - c (j, 0)|) (fun j ↦ |α - c (j, 1)|) Np hA hB
    (fun j ↦ Complex.abs_arg_le_pi _) (hcount _ (hx1 mid)) hNp
    (fun j hj ↦ by
      have h8 : 8 * τ < qp j := by
        by_contra h; exact hj (mem_filter.mpr ⟨mem_univ _, not_lt.mp h⟩)
      refine ⟨h8, ?_⟩
      rw [hθp j]
      have h1 := angDist_sub_le (mid - φ j) (mid - α)
      rw [show mid - φ j - (mid - α) = α - φ j by ring, ← hqp j] at h1
      linarith)
    (fun j hj ↦ by
      have hj' : j ∈ Np ∪ Nm := mem_union_left _ hj
      refine ⟨abs_pos.mpr (sub_ne_zero.mpr (hne j 0 hj')),
        abs_pos.mpr (sub_ne_zero.mpr (hne j 1 hj')), ?_⟩
      rw [hθp j]
      have h := angDist_ge_min (x := α - φ j) (by linarith [hφ2 j]) (by linarith [hφ1 j])
      have e0 : c (j, 0) = φ j := rfl
      have e1 : c (j, 1) = φ j + 2 * π := rfl
      rw [e0, e1, show α - (φ j + 2 * π) = α - φ j - 2 * π by ring]
      exact h)
  -- the `-` ray
  obtain ⟨hnem, hsumm⟩ := ray_sum_bound hτ hτ1 hb0 hlb (hzm ▸ hρ1) (hzm ▸ hρ2) qm
    (fun j ↦ |α - c (j, 2)|) (fun j ↦ |α - c (j, 3)|) Nm hA hB
    (fun j ↦ Complex.abs_arg_le_pi _) (hcount _ (hx1 (-mid))) hNm
    (fun j hj ↦ by
      have h8 : 8 * τ < qm j := by
        by_contra h; exact hj (mem_filter.mpr ⟨mem_univ _, not_lt.mp h⟩)
      refine ⟨h8, ?_⟩
      rw [hθm j]
      have h1 := angDist_sub_le (-mid - φ j) (-(mid - α))
      rw [show -mid - φ j - -(mid - α) = -(α + φ j) by ring, ← hqm j, angDist_neg,
        angDist_neg] at h1
      linarith)
    (fun j hj ↦ by
      have hj' : j ∈ Np ∪ Nm := mem_union_right _ hj
      refine ⟨abs_pos.mpr (sub_ne_zero.mpr (hne j 2 hj')),
        abs_pos.mpr (sub_ne_zero.mpr (hne j 3 hj')), ?_⟩
      rw [hθm j]
      have h := angDist_ge_min (x := α + φ j) (by linarith [hφ1 j]) (by linarith [hφ2 j])
      have e2 : c (j, 2) = -φ j := rfl
      have e3 : c (j, 3) = 2 * π - φ j := rfl
      rw [e2, e3, show α - -φ j = α + φ j by ring,
        show α - (2 * π - φ j) = α + φ j - 2 * π by ring]
      exact h)
  have hP := sum_two_le_product Np Nm (fun p ↦ max 0 (Real.log (τ / |α - c p|))) hfnn
  have hM := sum_two_le_product' Np Nm (fun p ↦ max 0 (Real.log (τ / |α - c p|))) hfnn
  refine ⟨⟨by nlinarith, by nlinarith⟩, fun j ↦ ⟨hnep j, hnem j⟩⟩

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.averaged_rays__sol := @SymBoolFunc.averaged_rays__sol
