-- Prove2me | solution 1 for SymBoolFunc.far_sector_core
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:54:36.906741+00:00
-- url     : https://prove2.me/submissions/282a390a-f235-4096-a4e5-4ffd779db6ef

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
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Theorems.hex_f9.hex_f8.Thm_SymBoolFunc_bilateral_gf
import Theorems.hex_95.hex_3a.Thm_SymBoolFunc_contour_identity
import Theorems.hex_fa.hex_d2.Thm_SymBoolFunc_norm_div_reverse_le
import Theorems.hex_40.hex_22.Thm_SymBoolFunc_testGFTilde_bound_far

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem sequenceShift_pow_apply (n : ℕ) (y : ℤ → K) (k : ℤ) :
    (sequenceShift ^ n) y k = y (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (sequenceShift ^ n) y (k + 1) = _
    rw [ih]
    congr 1
    push_cast
    ring

/-- Evaluating a polynomial at the shift gives the coefficient sum used in recurrences. -/
theorem aeval_sequenceShift_apply (P : K[X]) (y : ℤ → K) (k : ℤ) :
    (aeval sequenceShift P) y k = P.sum (fun j a ↦ y (k + j) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree),
    ← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Fin.sum_univ_eq_sum_range]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, sequenceShift_pow_apply, mul_comm]

theorem twoSidedPolynomialRecurrence_iff_aeval {P : K[X]} {y : ℤ → K} :
    TwoSidedPolynomialRecurrence y P ↔ (aeval sequenceShift P) y = 0 := by
  simp only [TwoSidedPolynomialRecurrence, funext_iff, aeval_sequenceShift_apply, Pi.zero_apply]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

/-- A monic complex polynomial is the product of `(X - a)^{m_a}` over its distinct roots. -/
theorem monic_eq_prod_roots_pow {P : ℂ[X]} (hP : P.Monic) :
    P = ∏ a ∈ P.roots.toFinset, (X - C a) ^ P.rootMultiplicity a := by
  classical
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
    IsAlgClosed.card_roots_eq_natDegree]
  rw [Finset.prod_multiset_map_count]
  apply Finset.prod_congr rfl
  intro a _
  rw [count_roots]

theorem rootPart_eq_filter {P : ℂ[X]} (hP : P ≠ 0) (Z : Finset ℂ) :
    rootPart P Z =
      ∏ a ∈ P.roots.toFinset.filter (· ∈ Z), (X - C a) ^ P.rootMultiplicity a := by
  classical
  rw [rootPart]
  symm
  apply Finset.prod_subset
  · intro a ha; exact (Finset.mem_filter.mp ha).2
  · intro a haZ ha
    have hnot : ¬ P.IsRoot a := by
      intro hr; apply ha
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hr), haZ⟩
    rw [rootMultiplicity_eq_zero hnot, pow_zero]

theorem monic_eq_rootPart_mul_rootCompl {P : ℂ[X]} (hP : P.Monic) (Z : Finset ℂ) :
    P = rootPart P Z * rootCompl P Z := by
  classical
  rw [rootPart_eq_filter hP.ne_zero, rootCompl, Finset.sdiff_eq_filter,
    Finset.prod_filter_mul_prod_filter_not]
  exact monic_eq_prod_roots_pow hP

theorem monic_rootPart (P : ℂ[X]) (Z : Finset ℂ) : (rootPart P Z).Monic :=
  monic_prod_of_monic _ _ fun a _ ↦ (monic_X_sub_C a).pow _

/-- The defining property of components: the component on `Z` satisfies `rootPart P Z`,
the remainder satisfies `rootCompl P Z`, and these two properties determine it. -/
theorem seqComponent_spec {P : ℂ[X]} (hP : P.Monic) {y : ℤ → ℂ}
    (hy : TwoSidedPolynomialRecurrence y P) (Z : Finset ℂ) :
    TwoSidedPolynomialRecurrence (seqComponent P Z y) (rootPart P Z) ∧
      TwoSidedPolynomialRecurrence (y - seqComponent P Z y) (rootCompl P Z) ∧
      ∀ u : ℤ → ℂ, TwoSidedPolynomialRecurrence u (rootPart P Z) →
        TwoSidedPolynomialRecurrence (y - u) (rootCompl P Z) → u = seqComponent P Z y := by
  have hPZ := monic_eq_rootPart_mul_rootCompl hP Z
  set h := isCoprime_rootPart_rootCompl P Z
  set a := Classical.choose h
  set b := Classical.choose (Classical.choose_spec h)
  have hab : a * rootPart P Z + b * rootCompl P Z = 1 :=
    Classical.choose_spec (Classical.choose_spec h)
  have hy' : aeval sequenceShift P y = 0 := twoSidedPolynomialRecurrence_iff_aeval.mp hy
  have hcomp : seqComponent P Z y = aeval sequenceShift (b * rootCompl P Z) y := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [twoSidedPolynomialRecurrence_iff_aeval, hcomp, ← Module.End.mul_apply, ← map_mul,
      show rootPart P Z * (b * rootCompl P Z) = b * P by rw [mul_left_comm, ← hPZ], map_mul,
      Module.End.mul_apply, hy', map_zero]
  · have hsub : y - seqComponent P Z y = aeval sequenceShift (a * rootPart P Z) y := by
      have : aeval sequenceShift (a * rootPart P Z) y +
          aeval sequenceShift (b * rootCompl P Z) y = y := by
        rw [← LinearMap.add_apply, ← map_add, hab, map_one, Module.End.one_apply]
      rw [hcomp]; exact (eq_sub_of_add_eq this).symm
    rw [twoSidedPolynomialRecurrence_iff_aeval, hsub, ← Module.End.mul_apply, ← map_mul,
      show rootCompl P Z * (a * rootPart P Z) = a * P by
        rw [mul_left_comm, mul_comm (rootCompl P Z), ← hPZ], map_mul,
      Module.End.mul_apply, hy', map_zero]
  · intro u hu hyu
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hu hyu
    have h1 : u = aeval sequenceShift (b * rootCompl P Z) u := by
      have : aeval sequenceShift (a * rootPart P Z) u +
          aeval sequenceShift (b * rootCompl P Z) u = u := by
        rw [← LinearMap.add_apply, ← map_add, hab, map_one, Module.End.one_apply]
      rw [map_mul, Module.End.mul_apply, hu, map_zero, zero_add] at this
      exact this.symm
    have h2 : aeval sequenceShift (b * rootCompl P Z) (y - u) = 0 := by
      rw [map_mul, Module.End.mul_apply, hyu, map_zero]
    rw [map_sub, sub_eq_zero] at h2
    rw [hcomp, h1, h2]

theorem shift_eq_zero {w : ℤ → K} (h : sequenceShift w = 0) : w = 0 := by
  funext k
  have := congrFun h (k - 1)
  simpa [sequenceShift] using this

/-- The minimal polynomial of a two-sided sequence does not vanish at zero. -/
theorem IsMinimalPolynomial.coeff_zero_ne_zero {y : ℤ → K} {P : K[X]}
    (hP : IsMinimalPolynomial y P) : P.coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨Q, hQ⟩ : X ∣ P := X_dvd_iff.mpr h0
  have hQrec : TwoSidedPolynomialRecurrence y Q := by
    have hy := twoSidedPolynomialRecurrence_iff_aeval.mp hP.2.1
    rw [hQ, map_mul, Module.End.mul_apply, aeval_X] at hy
    exact twoSidedPolynomialRecurrence_iff_aeval.mpr (shift_eq_zero hy)
  have hdvd := hP.2.2 Q hQrec
  have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact hP.1.ne_zero hQ
  have hle := natDegree_le_of_dvd hdvd hQ0
  rw [hQ, natDegree_mul X_ne_zero hQ0, natDegree_X] at hle
  omega

/-- Complementary components add up to the sequence. -/
theorem sub_seqComponent {P : ℂ[X]} (hP : P.Monic) {y : ℤ → ℂ}
    (hy : TwoSidedPolynomialRecurrence y P) (Z : Finset ℂ) :
    y - seqComponent P Z y = seqComponent P (P.roots.toFinset \ Z) y := by
  classical
  set W := P.roots.toFinset \ Z
  obtain ⟨h1, h2, _⟩ := seqComponent_spec hP hy Z
  obtain ⟨_, _, huniq⟩ := seqComponent_spec hP hy W
  apply huniq
  · exact h2
  · have hW : rootCompl P W = rootPart P Z := by
      rw [rootCompl, rootPart_eq_filter hP.ne_zero Z]
      apply Finset.prod_congr _ (fun _ _ ↦ rfl)
      ext a
      simp [W]
    rw [sub_sub_cancel, hW]
    exact h1

end SymBoolFunc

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

theorem monic_rootCompl (P : ℂ[X]) (Z : Finset ℂ) : (rootCompl P Z).Monic :=
  monic_prod_of_monic _ _ fun a _ ↦ (monic_X_sub_C a).pow _

/-- The component of a sequence on a set of roots has the corresponding factor of the minimal
polynomial as its minimal polynomial. -/
theorem IsMinimalPolynomial.component {P : ℂ[X]} {y : ℤ → ℂ} (hP : IsMinimalPolynomial y P)
    (Z : Finset ℂ) : IsMinimalPolynomial (seqComponent P Z y) (rootPart P Z) := by
  obtain ⟨h1, h2, _⟩ := seqComponent_spec hP.1 hP.2.1 Z
  refine ⟨monic_rootPart P Z, h1, fun Q hQ ↦ ?_⟩
  have hdiv : P ∣ Q * rootCompl P Z := by
    apply hP.2.2
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hQ h2 ⊢
    have e : (aeval sequenceShift (Q * rootCompl P Z)) y =
        (aeval sequenceShift (Q * rootCompl P Z)) (seqComponent P Z y) +
          (aeval sequenceShift (Q * rootCompl P Z)) (y - seqComponent P Z y) := by
      rw [← map_add]; congr 1; abel
    have e1 : (aeval sequenceShift (Q * rootCompl P Z)) (seqComponent P Z y) = 0 := by
      rw [mul_comm, map_mul, Module.End.mul_apply, hQ, map_zero]
    have e2 : (aeval sequenceShift (Q * rootCompl P Z)) (y - seqComponent P Z y) = 0 := by
      rw [map_mul, Module.End.mul_apply, h2, map_zero]
    rw [e, e1, e2, add_zero]
  have hPZ := monic_eq_rootPart_mul_rootCompl hP.1 Z
  have h' : rootPart P Z * rootCompl P Z ∣ Q * rootCompl P Z := by rw [← hPZ]; exact hdiv
  exact (mul_dvd_mul_iff_right (monic_rootCompl P Z).ne_zero).mp h'

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset
open scoped ComplexConjugate Real

theorem angDist_le_abs (x : ℝ) : angDist x ≤ |x| := abs_arg_exp_mul_I_le x

theorem angDist_neg (x : ℝ) : angDist (-x) = angDist x := by
  unfold angDist
  have h : Complex.exp (((-x : ℝ) : ℂ) * Complex.I) = conj (Complex.exp (x * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring_nf
  rw [h, Complex.arg_conj]
  split_ifs with h' <;> simp [h', abs_neg]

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

open MeasureTheory

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset
open scoped Real Interval

theorem eval_reverse_eq (P : ℂ[X]) {z : ℂ} (hz : z ≠ 0) :
    P.reverse.eval z = z ^ P.natDegree * P.eval z⁻¹ := by
  let _ := invertibleOfNonzero (inv_ne_zero hz)
  have h := eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹ P
  rw [invOf_eq_inv, inv_inv] at h
  change P.reverse.eval z * z⁻¹ ^ P.natDegree = P.eval z⁻¹ at h
  rw [← h, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]

open scoped ComplexConjugate

theorem eval_reverse_eq_prod {P : ℂ[X]} (hPm : P.Monic) (z : ℂ) :
    P.reverse.eval z = (P.roots.map fun a ↦ 1 - a * z).prod := by
  have hP := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPm
    IsAlgClosed.card_roots_eq_natDegree
  by_cases hz : z = 0
  · subst hz
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hPm.leadingCoeff]
    simp
  have hev : P.eval z⁻¹ = (P.roots.map fun a ↦ z⁻¹ - a).prod := by
    conv_lhs => rw [← hP]
    rw [eval_multiset_prod, Multiset.map_map]
    simp
  rw [eval_reverse_eq P hz, hev, ← IsAlgClosed.card_roots_eq_natDegree]
  calc z ^ Multiset.card P.roots * (P.roots.map fun a ↦ z⁻¹ - a).prod
      = (P.roots.map fun _ ↦ z).prod * (P.roots.map fun a ↦ z⁻¹ - a).prod := by
        rw [Multiset.map_const', Multiset.prod_replicate]
    _ = (P.roots.map fun a ↦ z * (z⁻¹ - a)).prod := (Multiset.prod_map_mul).symm
    _ = _ := by
        congr 1
        refine Multiset.map_congr rfl fun a _ ↦ ?_
        field_simp

open Complex in
/-- A circle integral in the coordinate `z = -e^{s + iθ}`, over any period. -/
theorem circleIntegral_eq_neg_exp (h : ℂ → ℂ) (s θ₀ : ℝ) :
    (∮ z in C(0, Real.exp s), h z) =
      I * ∫ θ in θ₀..θ₀ + 2 * π,
        -Complex.exp (s + θ * I) * h (-Complex.exp (s + θ * I)) := by
  set F : ℝ → ℂ := fun θ ↦ -Complex.exp (s + θ * I) * h (-Complex.exp (s + θ * I)) with hF
  have hper : Function.Periodic F (2 * π) := by
    intro θ
    simp only [hF]
    have : Complex.exp (s + ((θ + 2 * π : ℝ) : ℂ) * I) = Complex.exp (s + θ * I) := by
      push_cast
      rw [show (s : ℂ) + (θ + 2 * π) * I = s + θ * I + 2 * π * I by ring, Complex.exp_add,
        Complex.exp_two_pi_mul_I, mul_one]
    rw [this]
  have hshift : ∀ θ : ℝ, circleMap 0 (Real.exp s) θ = -Complex.exp (s + ((θ - π : ℝ) : ℂ) * I) := by
    intro θ
    rw [circleMap_zero]
    push_cast
    rw [show (s : ℂ) + (θ - π) * I = s + θ * I - π * I by ring, Complex.exp_sub,
      Complex.exp_pi_mul_I, Complex.exp_add]
    ring
  rw [← intervalIntegral.integral_const_mul, circleIntegral]
  have e1 : (fun θ : ℝ ↦ deriv (circleMap 0 (Real.exp s)) θ • h (circleMap 0 (Real.exp s) θ)) =
      fun θ ↦ I * F (θ - π) := by
    funext θ
    rw [deriv_circleMap, hshift θ, smul_eq_mul]
    simp only [hF]
    ring
  rw [e1, intervalIntegral.integral_comp_sub_right (fun θ ↦ I * F θ),
    show (0 : ℝ) - π = -π by ring, show 2 * π - π = -π + 2 * π by ring]
  have hper' : Function.Periodic (fun θ ↦ I * F θ) (2 * π) := fun θ ↦ by
    simp only [hper θ]
  exact hper'.intervalIntegral_add_eq (-π) θ₀

open Complex in
/-- Cauchy's theorem for a rectangle, in the form used below. -/
theorem rect_cauchy {g : ℂ → ℂ} {a b c d : ℝ}
    (H : DifferentiableOn ℂ g ([[a, b]] ×ℂ [[c, d]])) :
    (∫ y in c..d, g (a + y * I)) - (∫ y in c..d, g (b + y * I)) =
      -I * ((∫ x in a..b, g (x + c * I)) - (∫ x in a..b, g (x + d * I))) := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn g (a + c * I) (b + d * I)
    (by simpa using H)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, smul_eq_mul] at h
  linear_combination I * h +
    ((∫ y in c..d, g (a + y * I)) - (∫ y in c..d, g (b + y * I))) * I_sq

open Complex in
theorem intervalIntegrable_vert {g : ℂ → ℂ} {a b c d ρ : ℝ}
    (H : ContinuousOn g ([[a, b]] ×ℂ [[c, d]])) (hρ : ρ ∈ [[a, b]]) :
    IntervalIntegrable (fun y : ℝ ↦ g (ρ + y * I)) MeasureTheory.volume c d := by
  refine ContinuousOn.intervalIntegrable (H.comp (by fun_prop) fun y hy ↦ ?_)
  simpa [mem_reProdIm] using ⟨hρ, hy⟩

open Complex in
theorem intervalIntegrable_horiz {g : ℂ → ℂ} {a b c d θ : ℝ}
    (H : ContinuousOn g ([[a, b]] ×ℂ [[c, d]])) (hθ : θ ∈ [[c, d]]) :
    IntervalIntegrable (fun x : ℝ ↦ g (x + θ * I)) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable (H.comp (by fun_prop) fun x hx ↦ ?_)
  simpa [mem_reProdIm] using ⟨hx, hθ⟩

open Complex MeasureTheory in
/-- The far-sector contour identity: the two vertical integrals of `g₂` over a full period
equal the boundary integral of `g₁ + g₂` over the far rectangle `[-τ,τ] × [α, 2π-α]`, when
`g₂` is holomorphic on the near rectangle `[-τ,τ] × [-α,α]` and `g₁` (which is `2πi`-periodic)
is holomorphic on the far rectangle. -/
theorem far_sector_contour {g₁ g₂ : ℂ → ℂ} {τ α : ℝ}
    (hper₁ : ∀ ζ, g₁ (ζ + 2 * π * I) = g₁ ζ)
    (hd₂ : DifferentiableOn ℂ g₂ ([[-τ, τ]] ×ℂ [[-α, α]]))
    (hd₁ : DifferentiableOn ℂ g₁ ([[-τ, τ]] ×ℂ [[α, 2 * π - α]]))
    (hc₂ : ∀ ρ : ℝ, (ρ = -τ ∨ ρ = τ) → Continuous fun θ : ℝ ↦ g₂ (ρ + θ * I)) :
    (∫ θ in -α..2 * π - α, g₂ (-τ + θ * I)) - (∫ θ in -α..2 * π - α, g₂ (τ + θ * I)) =
      ((∫ θ in α..2 * π - α, g₁ (-τ + θ * I) + g₂ (-τ + θ * I)) -
          ∫ θ in α..2 * π - α, g₁ (τ + θ * I) + g₂ (τ + θ * I)) +
        I * ((∫ x in -τ..τ, g₁ (x + α * I) + g₂ (x + α * I)) -
          ∫ x in -τ..τ, g₁ (x + -α * I) + g₂ (x + -α * I)) := by
  have hi2v : ∀ ρ : ℝ, (ρ = -τ ∨ ρ = τ) → ∀ a b : ℝ,
      IntervalIntegrable (fun θ : ℝ ↦ g₂ (ρ + θ * I)) volume a b :=
    fun ρ hρ a b ↦ (hc₂ ρ hρ).intervalIntegrable a b
  have hi1v : ∀ ρ ∈ [[-τ, τ]],
      IntervalIntegrable (fun θ : ℝ ↦ g₁ (ρ + θ * I)) volume α (2 * π - α) :=
    fun ρ hρ ↦ intervalIntegrable_vert hd₁.continuousOn hρ
  have hi1h : ∀ θ ∈ [[α, 2 * π - α]],
      IntervalIntegrable (fun x : ℝ ↦ g₁ (x + θ * I)) volume (-τ) τ :=
    fun θ hθ ↦ intervalIntegrable_horiz hd₁.continuousOn hθ
  have hi2h : ∀ θ ∈ [[-α, α]],
      IntervalIntegrable (fun x : ℝ ↦ g₂ (x + θ * I)) volume (-τ) τ :=
    fun θ hθ ↦ intervalIntegrable_horiz hd₂.continuousOn hθ
  have hg1top : (fun x : ℝ ↦ g₁ (x + ((2 * π - α : ℝ) : ℂ) * I)) =
      fun x : ℝ ↦ g₁ (x + ((-α : ℝ) : ℂ) * I) := by
    funext x
    conv_rhs => rw [← hper₁]
    congr 1
    push_cast
    ring
  have hnear := rect_cauchy hd₂
  have hfar := rect_cauchy hd₁
  rw [hg1top] at hfar
  have hi1m : IntervalIntegrable (fun x : ℝ ↦ g₁ (x + ((-α : ℝ) : ℂ) * I)) volume (-τ) τ := by
    rw [← hg1top]; exact hi1h _ Set.right_mem_uIcc
  push_cast at hnear hfar hi1m
  have hl := hi2v (-τ) (Or.inl rfl)
  have hr := hi2v τ (Or.inr rfl)
  push_cast at hl
  rw [← intervalIntegral.integral_add_adjacent_intervals (hl (-α) α) (hl α (2 * π - α)),
    ← intervalIntegral.integral_add_adjacent_intervals (hr (-α) α) (hr α (2 * π - α))]
  have h1 := hi1v (-τ) Set.left_mem_uIcc
  push_cast at h1
  rw [intervalIntegral.integral_add h1 (hl _ _),
    intervalIntegral.integral_add (hi1v τ Set.right_mem_uIcc) (hr _ _),
    intervalIntegral.integral_add (hi1h α Set.left_mem_uIcc) (hi2h α Set.right_mem_uIcc)]
  have h2 := hi2h (-α) Set.left_mem_uIcc
  push_cast at h2
  rw [intervalIntegral.integral_add hi1m h2]
  linear_combination hnear - hfar

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped Real Interval ComplexConjugate

theorem rootAngle_inv (a : ℂ) : rootAngle a⁻¹ = rootAngle a := by
  unfold rootAngle
  rw [neg_inv, Complex.arg_inv]
  split_ifs with h
  · rw [h]
  · rw [abs_neg]

theorem rootAngle_neg_exp (x y : ℝ) :
    rootAngle (-Complex.exp (x + y * Complex.I)) = angDist y := by
  unfold rootAngle angDist
  rw [neg_neg, Complex.exp_add, ← Complex.ofReal_exp, Complex.arg_real_mul _ (Real.exp_pos x)]

theorem angDist_ge_of_mem {y α : ℝ} (hα : 0 ≤ α) (h1 : α ≤ y) (h2 : y ≤ 2 * π - α) :
    α ≤ angDist y := by
  refine le_trans ?_ (angDist_ge_min (by linarith [Real.pi_pos]) (by linarith))
  rw [le_min_iff]
  constructor
  · rw [abs_of_nonneg (by linarith)]; exact h1
  · rw [abs_of_nonpos (by linarith)]; linarith

theorem mem_roots_rootPart {P : ℂ[X]} (hP : P.Monic) {Z : Finset ℂ} {b : ℂ}
    (hb : b ∈ (rootPart P Z).roots) : b ∈ Z ∧ b ∈ P.roots := by
  have hne := (monic_rootPart P Z).ne_zero
  have hroot := (mem_roots hne).mp hb
  refine ⟨?_, Multiset.mem_of_le (roots.le_of_dvd hP.ne_zero
    (Dvd.intro _ (monic_eq_rootPart_mul_rootCompl hP Z).symm)) hb⟩
  rw [IsRoot, rootPart, eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨a, ha, h0⟩ := hroot
  rw [eval_pow, eval_sub, eval_X, eval_C] at h0
  have := eq_zero_of_pow_eq_zero h0
  rwa [sub_eq_zero.mp this]

theorem differentiableAt_testGFTilde (n : ℕ) (f : ℂ[X]) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (testGFTilde n f) z := by
  have e : testGFTilde n f = fun z ↦ ∑ k ∈ range (n + 1),
      (testGF n f).coeff k * z ^ ((n / 2 : ℕ) - (k : ℤ)) := rfl
  rw [e]
  exact DifferentiableAt.fun_sum fun k _ ↦
    (differentiableAt_const _).mul (differentiableAt_zpow.mpr (Or.inl hz))

/-- The integrand `g(ζ) = (N/D)(-e^ζ) S̃_f(-e^ζ)` of the far-sector contour. -/
noncomputable def contourIntegrand (N D : ℂ[X]) (n : ℕ) (f : ℂ[X]) (ζ : ℂ) : ℂ :=
  N.eval (-Complex.exp ζ) / D.eval (-Complex.exp ζ) * testGFTilde n f (-Complex.exp ζ)

theorem differentiableAt_contourIntegrand (N D : ℂ[X]) (n : ℕ) (f : ℂ[X]) {ζ : ℂ}
    (hD : D.eval (-Complex.exp ζ) ≠ 0) :
    DifferentiableAt ℂ (contourIntegrand N D n f) ζ := by
  have he : DifferentiableAt ℂ (fun ζ ↦ -Complex.exp ζ) ζ := Complex.differentiableAt_exp.neg
  have h1 : DifferentiableAt ℂ (fun ζ ↦ N.eval (-Complex.exp ζ)) ζ :=
    N.differentiable.differentiableAt.comp ζ he
  have h2 : DifferentiableAt ℂ (fun ζ ↦ D.eval (-Complex.exp ζ)) ζ :=
    D.differentiable.differentiableAt.comp ζ he
  have h3 : DifferentiableAt ℂ (fun ζ ↦ testGFTilde n f (-Complex.exp ζ)) ζ :=
    DifferentiableAt.comp (g := testGFTilde n f) ζ
      (differentiableAt_testGFTilde n f (neg_ne_zero.mpr (Complex.exp_ne_zero ζ))) he
  exact (h1.div h2 hD).mul h3

theorem contourIntegrand_periodic (N D : ℂ[X]) (n : ℕ) (f : ℂ[X]) (ζ : ℂ) :
    contourIntegrand N D n f (ζ + 2 * π * Complex.I) = contourIntegrand N D n f ζ := by
  simp only [contourIntegrand, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

open Complex in
/-- Lemma `lem:contour-identity` in the coordinate `ζ`, for a rational generating function. -/
theorem pairing_eq_contourIntegrand {w : ℤ → ℂ} {Q N : ℂ[X]} (hw : IsMinimalPolynomial w Q)
    {η τ : ℝ} (hroots : ∀ a ∈ Q.roots, rootDrift a ≤ η) (hητ : η < τ) {n : ℕ} (f : ℂ[X])
    (hin : ∀ z : ℂ, ‖z‖ = Real.exp (-τ) → gfInner w n z = N.eval z / Q.reverse.eval z)
    (hout : ∀ z : ℂ, ‖z‖ = Real.exp τ → gfOuter w n z = N.eval z / Q.reverse.eval z)
    (α : ℝ) :
    testPairing n f w = (2 * π : ℂ)⁻¹ *
      ((∫ θ in -α..2 * π - α, contourIntegrand N Q.reverse n f (-τ + θ * I)) -
        ∫ θ in -α..2 * π - α, contourIntegrand N Q.reverse n f (τ + θ * I)) := by
  rw [contour_identity hw hroots hητ n f]
  rw [circleIntegral.integral_congr (R := Real.exp (-τ)) (Real.exp_pos _).le
      (f := fun z ↦ gfInner w n z * testGFTilde n f z / z)
      (g := fun z ↦ N.eval z / Q.reverse.eval z * testGFTilde n f z / z)
      (fun z hz ↦ congrArg (fun t ↦ t * testGFTilde n f z / z)
        (hin z (mem_sphere_zero_iff_norm.mp hz))),
    circleIntegral.integral_congr (R := Real.exp τ) (Real.exp_pos _).le
      (f := fun z ↦ gfOuter w n z * testGFTilde n f z / z)
      (g := fun z ↦ N.eval z / Q.reverse.eval z * testGFTilde n f z / z)
      (fun z hz ↦ congrArg (fun t ↦ t * testGFTilde n f z / z)
        (hout z (mem_sphere_zero_iff_norm.mp hz))),
    circleIntegral_eq_neg_exp _ (-τ) (-α), circleIntegral_eq_neg_exp _ τ (-α)]
  have e : ∀ s : ℝ, (fun θ : ℝ ↦ -Complex.exp (s + θ * I) *
      (N.eval (-Complex.exp (s + θ * I)) / Q.reverse.eval (-Complex.exp (s + θ * I)) *
        testGFTilde n f (-Complex.exp (s + θ * I)) / -Complex.exp (s + θ * I))) =
      fun θ : ℝ ↦ contourIntegrand N Q.reverse n f (s + θ * I) := by
    intro s
    funext θ
    have h0 : -Complex.exp (s + θ * I) ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
    unfold contourIntegrand
    field_simp
  rw [e, e, show -α + 2 * π = 2 * π - α by ring]
  push_cast
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem testPairing_sub (n : ℕ) (f : ℂ[X]) (a b : ℤ → ℂ) :
    testPairing n f (a - b) = testPairing n f a - testPairing n f b := by
  simp only [testPairing, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem eval_reverse_ne_zero {Q : ℂ[X]} (hQ : Q.Monic) {w : ℂ} (h : ∀ a ∈ Q.roots, w ≠ a⁻¹) :
    Q.reverse.eval w ≠ 0 := by
  rw [eval_reverse_eq_prod hQ]
  refine Multiset.prod_ne_zero fun h0 ↦ ?_
  obtain ⟨a, ha, h1⟩ := Multiset.mem_map.mp h0
  have ha0 : a ≠ 0 := by rintro rfl; simp at h1
  apply h a ha
  field_simp
  linear_combination -h1

theorem rootAngle_neg_exp' (ζ : ℂ) : rootAngle (-Complex.exp ζ) = angDist ζ.im := by
  conv_lhs => rw [← Complex.re_add_im ζ]
  exact rootAngle_neg_exp ζ.re ζ.im

theorem norm_bounds_drift {a : ℂ} {η : ℝ} (h : Real.exp (-η) ≤ ‖a‖ ∧ ‖a‖ ≤ Real.exp η) :
    rootDrift a ≤ η := by
  have hpos : 0 < ‖a‖ := (Real.exp_pos _).trans_le h.1
  rw [rootDrift, abs_le]
  constructor
  · have := Real.log_le_log (Real.exp_pos _) h.1; rwa [Real.log_exp] at this
  · have := Real.log_le_log hpos h.2; rwa [Real.log_exp] at this

theorem ne_inv_of_norm {a w : ℂ} {η : ℝ} (h : Real.exp (-η) ≤ ‖a‖ ∧ ‖a‖ ≤ Real.exp η)
    (hw : ‖w‖ < Real.exp (-η) ∨ Real.exp η < ‖w‖) : w ≠ a⁻¹ := by
  rintro rfl
  have hpos : 0 < ‖a‖ := (Real.exp_pos _).trans_le h.1
  rw [norm_inv] at hw
  rcases hw with hw | hw
  · have : Real.exp η ≥ ‖a‖ := h.2
    have h2 : ‖a‖⁻¹ ≥ (Real.exp η)⁻¹ := inv_anti₀ hpos this
    rw [← Real.exp_neg] at h2
    linarith
  · have h2 : ‖a‖⁻¹ ≤ (Real.exp (-η))⁻¹ := inv_anti₀ (Real.exp_pos _) h.1
    rw [← Real.exp_neg, neg_neg] at h2
    linarith

open Complex MeasureTheory in
/-- The analytic core of Lemma `lem:far-sector`: for a recurrence `v` with minimal polynomial
`P` whose roots have drift at most `η`, an angle `α` carrying no root, a bound `E₀` for the
outer generating function on `|z| = e^{2τ}` and a bound `Gm` for the Green sums on the
contour, the pairing with the component of angle at least `α` is bounded by the contour. -/
theorem far_sector_core__sol {v : ℤ → ℂ} {P : ℂ[X]} (hv : IsMinimalPolynomial v P) {η τ α : ℝ}
    (hη : 0 < η) (hητ : 4 * η ≤ τ) (hτα : 4 * τ ≤ α) (hα : α ≤ 1 / 16)
    (hroots : ∀ a ∈ P.roots, Real.exp (-η) ≤ ‖a‖ ∧ ‖a‖ ≤ Real.exp η)
    (hangle : ∀ a ∈ P.roots, rootAngle a ≠ α) {n : ℕ} (hn : 0 < n) {E₀ Gm : ℝ}
    (hE : ∀ w : ℂ, ‖w‖ = Real.exp (2 * τ) → ‖gfOuter v n w‖ ≤ E₀)
    (hGc : ∀ w : ℂ, (‖w‖ = Real.exp τ ∨ ‖w‖ = Real.exp (-τ)) →
      (P.roots.map fun a ↦ greenTerm (Real.exp (2 * τ)) w a⁻¹).sum ≤ Gm)
    (hGr : ∀ ρ : ℝ, |ρ| ≤ τ →
      (P.roots.map fun a ↦ greenTerm (Real.exp (2 * τ)) (-Complex.exp (ρ + α * I)) a⁻¹).sum ≤
        Gm ∧
      (P.roots.map fun a ↦ greenTerm (Real.exp (2 * τ)) (-Complex.exp (ρ - α * I)) a⁻¹).sum ≤
        Gm)
    (f : ℂ[X]) (hdeg : (f.natDegree : ℝ) ≤ n * α ^ 2 / 2) :
    ‖testPairing n f v -
        testPairing n f (seqComponent P (P.roots.toFinset.filter fun a ↦ rootAngle a < α) v)‖ ≤
      (4 * π + 4 * τ) / (2 * π) * (E₀ * Real.exp Gm) *
        (Real.exp (τ / 2) * polyDiskNorm (binTransform n f) (4 / 3 * n * α) *
          (2 * Real.cos (α / 2)) ^ n * Real.exp (n * τ ^ 2 / 2)) := by
  classical
  have hτ : 0 < τ := by linarith
  have hα0 : 0 < α := by linarith
  have hηlt : η < τ := by linarith
  have hαπ : α < π := by linarith [Real.pi_gt_three]
  set Z := P.roots.toFinset.filter fun a ↦ rootAngle a < α with hZ
  set Zc := P.roots.toFinset \ Z with hZc
  set vN := seqComponent P Z v with hvNdef
  set vF := seqComponent P Zc v with hvFdef
  have hsub : v - vN = vF := sub_seqComponent hv.1 hv.2.1 Z
  set PN := rootPart P Z with hPNdef
  set PF := rootPart P Zc with hPFdef
  have hPdec : P = PN * PF := monic_eq_rootPart_mul_rootCompl hv.1 Z
  have hvN := hv.component Z
  have hvF := hv.component Zc
  have hrN : ∀ a ∈ PN.roots, a ∈ Z ∧ a ∈ P.roots := fun a ha ↦ mem_roots_rootPart hv.1 ha
  have hrF : ∀ a ∈ PF.roots, a ∈ Zc ∧ a ∈ P.roots := fun a ha ↦ mem_roots_rootPart hv.1 ha
  have hangN : ∀ a ∈ PN.roots, rootAngle a < α := fun a ha ↦
    (Finset.mem_filter.mp (hrN a ha).1).2
  have hangF : ∀ a ∈ PF.roots, α < rootAngle a := fun a ha ↦ by
    obtain ⟨h1, h2⟩ := hrF a ha
    have hnot : ¬ rootAngle a < α := fun h ↦ (Finset.mem_sdiff.mp h1).2
      (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr h2, h⟩)
    exact lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm (hangle a h2))
  -- the rational generating functions
  obtain ⟨NN, hNi, hNo⟩ := bilateral_gf hvN.1 hvN.coeff_zero_ne_zero hvN.2.1 (Real.exp_pos η)
    (fun a ha ↦ hroots a (hrN a ha).2) ((n / 2 : ℕ) : ℤ)
  obtain ⟨NF, hFi, hFo⟩ := bilateral_gf hvF.1 hvF.coeff_zero_ne_zero hvF.2.1 (Real.exp_pos η)
    (fun a ha ↦ hroots a (hrF a ha).2) ((n / 2 : ℕ) : ℤ)
  have hsmall : ∀ z : ℂ, ‖z‖ = Real.exp (-τ) → ‖z‖ * Real.exp η < 1 := fun z hz ↦ by
    rw [hz, ← Real.exp_add, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hlarge : ∀ z : ℂ, Real.exp τ ≤ ‖z‖ → 1 < ‖z‖ * Real.exp (-η) := fun z hz ↦ by
    have : Real.exp τ * Real.exp (-η) ≤ ‖z‖ * Real.exp (-η) :=
      mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
    rw [← Real.exp_add] at this
    refine lt_of_lt_of_le ?_ this
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  -- the pairing with the far component as a contour integral
  have hpair := pairing_eq_contourIntegrand hvF
    (fun a ha ↦ norm_bounds_drift (hroots a (hrF a ha).2)) hηlt f
    (fun z hz ↦ (hFi z (hsmall z hz)).tsum_eq)
    (fun z hz ↦ by
      rw [gfOuter, (hFo z (hlarge z hz.ge)).tsum_eq, neg_neg]) α
  set gN := contourIntegrand NN PN.reverse n f with hgN
  set gF := contourIntegrand NF PF.reverse n f with hgF
  -- pole avoidance
  have hpoleN : ∀ w : ℂ, α ≤ rootAngle w → ∀ a ∈ PN.roots, w ≠ a⁻¹ := fun w hw a ha h ↦ by
    have := hangN a ha; rw [← rootAngle_inv, ← h] at this; linarith
  have hpoleF : ∀ w : ℂ, rootAngle w ≤ α → ∀ a ∈ PF.roots, w ≠ a⁻¹ := fun w hw a ha h ↦ by
    have := hangF a ha; rw [← rootAngle_inv, ← h] at this; linarith
  have hdF : DifferentiableOn ℂ gF ([[-τ, τ]] ×ℂ [[-α, α]]) := fun ζ hζ ↦ by
    refine (differentiableAt_contourIntegrand _ _ n f
      (eval_reverse_ne_zero hvF.1 (hpoleF _ ?_))).differentiableWithinAt
    rw [rootAngle_neg_exp']
    have h2 := (Complex.mem_reProdIm.mp hζ).2
    rw [Set.uIcc_of_le (by linarith)] at h2
    exact (angDist_le_abs _).trans (abs_le.mpr ⟨h2.1, h2.2⟩)
  have hdN : DifferentiableOn ℂ gN ([[-τ, τ]] ×ℂ [[α, 2 * π - α]]) := fun ζ hζ ↦ by
    refine (differentiableAt_contourIntegrand _ _ n f
      (eval_reverse_ne_zero hvN.1 (hpoleN _ ?_))).differentiableWithinAt
    rw [rootAngle_neg_exp']
    have h2 := (Complex.mem_reProdIm.mp hζ).2
    rw [Set.uIcc_of_le (by linarith)] at h2
    exact angDist_ge_of_mem hα0.le h2.1 h2.2
  have hnormw : ∀ ρ θ : ℝ, ‖-Complex.exp (ρ + θ * I)‖ = Real.exp ρ := fun ρ θ ↦ by
    rw [norm_neg, Complex.norm_exp]; simp
  have hcF : ∀ ρ : ℝ, (ρ = -τ ∨ ρ = τ) → Continuous fun θ : ℝ ↦ gF (ρ + θ * I) := by
    intro ρ hρ
    refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
    have hD : PF.reverse.eval (-Complex.exp (ρ + θ * I)) ≠ 0 := by
      refine eval_reverse_ne_zero hvF.1 fun a ha ↦ ne_inv_of_norm (hroots a (hrF a ha).2) ?_
      rw [hnormw]
      rcases hρ with rfl | rfl
      · left; exact Real.exp_lt_exp.mpr (by linarith)
      · right; exact Real.exp_lt_exp.mpr (by linarith)
    have h1 : ContinuousAt gF ((ρ : ℂ) + θ * I) :=
      (differentiableAt_contourIntegrand _ _ n f hD).continuousAt
    exact h1.comp (f := fun θ : ℝ ↦ (ρ : ℂ) + θ * I) (by fun_prop)
  have hcont := far_sector_contour (contourIntegrand_periodic NN PN.reverse n f) hdF hdN hcF
  -- the rational function `R = R_N + R_F` and its bound
  have hPrev : P.reverse = PN.reverse * PF.reverse := by rw [hPdec, reverse_mul_of_domain]
  have hnotpole : ∀ w : ℂ, (∀ a ∈ P.roots, w ≠ a⁻¹) →
      PN.reverse.eval w ≠ 0 ∧ PF.reverse.eval w ≠ 0 := fun w hw ↦
    ⟨eval_reverse_ne_zero hvN.1 fun a ha ↦ hw a (hrN a ha).2,
      eval_reverse_ne_zero hvF.1 fun a ha ↦ hw a (hrF a ha).2⟩
  set N' := NN * PF.reverse + NF * PN.reverse with hN'
  have hRe : ∀ w : ℂ, (∀ a ∈ P.roots, w ≠ a⁻¹) →
      NN.eval w / PN.reverse.eval w + NF.eval w / PF.reverse.eval w =
        N'.eval w / P.reverse.eval w := by
    intro w hw
    obtain ⟨h1, h2⟩ := hnotpole w hw
    rw [hPrev, hN', eval_add, eval_mul, eval_mul, eval_mul]
    field_simp
  have hgfo : ∀ w : ℂ, ‖w‖ = Real.exp (2 * τ) →
      gfOuter v n w = NN.eval w / PN.reverse.eval w + NF.eval w / PF.reverse.eval w := by
    intro w hw
    have hw' : Real.exp τ ≤ ‖w‖ := by rw [hw]; exact Real.exp_le_exp.mpr (by linarith)
    have hs := (hNo w (hlarge w hw')).add (hFo w (hlarge w hw'))
    have hvv : ∀ k, v k = vN k + vF k := fun k ↦ by
      rw [← hsub]; simp
    rw [gfOuter]
    have e : (fun j : ℕ ↦ v ((n / 2 : ℕ) - ((j + 1 : ℕ) : ℤ)) * w⁻¹ ^ (j + 1)) =
        fun j : ℕ ↦ vN ((n / 2 : ℕ) - ((j + 1 : ℕ) : ℤ)) * w⁻¹ ^ (j + 1) +
          vF ((n / 2 : ℕ) - ((j + 1 : ℕ) : ℤ)) * w⁻¹ ^ (j + 1) := by
      funext j; rw [hvv, add_mul]
    rw [e, hs.tsum_eq]
    ring
  have hE0 : 0 ≤ E₀ := (norm_nonneg _).trans (hE (Real.exp (2 * τ) : ℂ) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]))
  have hb : ∀ a ∈ P.roots, (Real.exp (2 * τ))⁻¹ < ‖a‖ := fun a ha ↦ by
    rw [← Real.exp_neg]
    exact lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith)) (hroots a ha).1
  have hE' : ∀ w : ℂ, ‖w‖ = Real.exp (2 * τ) → ‖N'.eval w / P.reverse.eval w‖ ≤ E₀ := by
    intro w hw
    have hwp : ∀ a ∈ P.roots, w ≠ a⁻¹ := fun a ha ↦ ne_inv_of_norm (hroots a ha)
      (Or.inr (by rw [hw]; exact Real.exp_lt_exp.mpr (by linarith)))
    rw [← hRe w hwp, ← hgfo w hw]
    exact hE w hw
  have hRb : ∀ w : ℂ, ‖w‖ < Real.exp (2 * τ) → (∀ a ∈ P.roots, w ≠ a⁻¹) →
      (P.roots.map fun a ↦ greenTerm (Real.exp (2 * τ)) w a⁻¹).sum ≤ Gm →
      ‖NN.eval w / PN.reverse.eval w + NF.eval w / PF.reverse.eval w‖ ≤ E₀ * Real.exp Gm := by
    intro w hw hwp hG
    rw [hRe w hwp]
    exact (norm_div_reverse_le hv.1 (Real.exp_pos _) hb hE' hw hwp).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hG) hE0)
  -- bounds on the four sides
  set T := Real.exp (τ / 2) * polyDiskNorm (binTransform n f) (4 / 3 * n * α) *
    (2 * Real.cos (α / 2)) ^ n * Real.exp (n * τ ^ 2 / 2) with hT
  have hgsum : ∀ ζ : ℂ, gN ζ + gF ζ = (NN.eval (-Complex.exp ζ) / PN.reverse.eval (-Complex.exp ζ) +
      NF.eval (-Complex.exp ζ) / PF.reverse.eval (-Complex.exp ζ)) *
        testGFTilde n f (-Complex.exp ζ) := fun ζ ↦ by
    simp only [hgN, hgF, contourIntegrand]; ring
  have hside : ∀ ρ θ : ℝ, |ρ| ≤ τ → α ≤ angDist θ → -Complex.exp (ρ + θ * I) ≠ 1 →
      (∀ a ∈ P.roots, -Complex.exp (ρ + θ * I) ≠ a⁻¹) →
      (P.roots.map fun a ↦ greenTerm (Real.exp (2 * τ)) (-Complex.exp (ρ + θ * I)) a⁻¹).sum ≤
        Gm →
      ‖gN (ρ + θ * I) + gF (ρ + θ * I)‖ ≤ E₀ * Real.exp Gm * T := by
    intro ρ θ hρ hθ h1 hp hG
    rw [hgsum, norm_mul]
    have hw : ‖-Complex.exp (ρ + θ * I)‖ < Real.exp (2 * τ) := by
      rw [hnormw]; exact Real.exp_lt_exp.mpr (by linarith [le_abs_self ρ])
    exact mul_le_mul (hRb _ hw hp hG) (testGFTilde_bound_far hn f hα0 hτα hα hρ hθ h1 hdeg)
      (norm_nonneg _) (by positivity)
  have hangα : angDist α = α := by rw [angDist_eq_abs (by linarith) hαπ.le, abs_of_pos hα0]
  have hangmα : angDist (-α) = α := by rw [angDist_neg, hangα]
  have hne1 : ∀ x θ : ℝ, angDist θ = α → -Complex.exp (x + θ * I) ≠ 1 := fun x θ hθ h ↦ by
    have := rootAngle_neg_exp x θ
    rw [h, hθ] at this
    have h1 : rootAngle 1 = π := by simp [rootAngle, Complex.arg_neg_one, abs_of_pos Real.pi_pos]
    rw [h1] at this; linarith
  have hpole_ang : ∀ x θ : ℝ, angDist θ = α → ∀ a ∈ P.roots, -Complex.exp (x + θ * I) ≠ a⁻¹ :=
    fun x θ hθ a ha h ↦ by
      have := rootAngle_neg_exp x θ
      rw [h, rootAngle_inv, hθ] at this
      exact hangle a ha this
  have hvert : ∀ ρ : ℝ, (ρ = -τ ∨ ρ = τ) → ∀ θ ∈ Ι α (2 * π - α),
      ‖gN (ρ + θ * I) + gF (ρ + θ * I)‖ ≤ E₀ * Real.exp Gm * T := by
    intro ρ hρ θ hθ
    rw [Set.uIoc_of_le (by linarith)] at hθ
    have hnw := hnormw ρ θ
    refine hside ρ θ (by rcases hρ with rfl | rfl <;> simp [abs_of_pos hτ])
      (angDist_ge_of_mem hα0.le hθ.1.le hθ.2) ?_ ?_ (hGc _ ?_)
    · intro h
      rw [h, norm_one] at hnw
      have := (Real.exp_eq_one_iff ρ).mp hnw.symm
      rcases hρ with rfl | rfl <;> linarith
    · exact fun a ha ↦ ne_inv_of_norm (hroots a ha) (by
        rw [hnw]; rcases hρ with rfl | rfl
        · left; exact Real.exp_lt_exp.mpr (by linarith)
        · right; exact Real.exp_lt_exp.mpr (by linarith))
    · rw [hnw]; rcases hρ with rfl | rfl
      · right; rfl
      · left; rfl
  set K := E₀ * Real.exp Gm * T with hK
  have hK0 : 0 ≤ K := by
    have := hvert τ (Or.inr rfl) (2 * π - α) (by
      rw [Set.uIoc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩)
    exact (norm_nonneg _).trans this
  have hhorp : ∀ x ∈ Ι (-τ) τ, ‖gN (x + α * I) + gF (x + α * I)‖ ≤ K := by
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    have hxτ : |x| ≤ τ := abs_le.mpr ⟨hx.1.le, hx.2⟩
    exact hside x α hxτ hangα.ge (hne1 x α hangα) (hpole_ang x α hangα) (hGr x hxτ).1
  have hhorm : ∀ x ∈ Ι (-τ) τ, ‖gN (x + -α * I) + gF (x + -α * I)‖ ≤ K := by
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    have hxτ : |x| ≤ τ := abs_le.mpr ⟨hx.1.le, hx.2⟩
    have h := hside x (-α) hxτ hangmα.ge (hne1 x (-α) hangmα) (hpole_ang x (-α) hangmα)
      (by
        have := (hGr x hxτ).2
        convert this using 5
        push_cast; ring_nf)
    push_cast at h
    exact h
  have hvl : ∀ θ ∈ Ι α (2 * π - α), ‖gN (-τ + θ * I) + gF (-τ + θ * I)‖ ≤ K := by
    intro θ hθ
    have := hvert (-τ) (Or.inl rfl) θ hθ
    push_cast at this
    exact this
  have hvr : ∀ θ ∈ Ι α (2 * π - α), ‖gN (τ + θ * I) + gF (τ + θ * I)‖ ≤ K :=
    fun θ hθ ↦ hvert τ (Or.inr rfl) θ hθ
  have i1 := intervalIntegral.norm_integral_le_of_norm_le_const hvl
  have i2 := intervalIntegral.norm_integral_le_of_norm_le_const hvr
  have i3 := intervalIntegral.norm_integral_le_of_norm_le_const hhorp
  have i4 := intervalIntegral.norm_integral_le_of_norm_le_const hhorm
  rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * π - α - α)] at i1 i2
  rw [abs_of_pos (by linarith : (0 : ℝ) < τ - -τ)] at i3 i4
  rw [← testPairing_sub, hsub, hpair, hcont]
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have h2π : ‖((2 * π : ℂ))⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv]; congr 1
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hπ]
  rw [norm_mul, h2π]
  set V1 := ∫ θ in α..2 * π - α, gN (-τ + θ * I) + gF (-τ + θ * I)
  set V2 := ∫ θ in α..2 * π - α, gN (τ + θ * I) + gF (τ + θ * I)
  set H1 := ∫ x in -τ..τ, gN (x + α * I) + gF (x + α * I)
  set H2 := ∫ x in -τ..τ, gN (x + -α * I) + gF (x + -α * I)
  have hX : ‖V1 - V2 + I * (H1 - H2)‖ ≤ K * (2 * π - α - α) + K * (2 * π - α - α) +
      (K * (τ - -τ) + K * (τ - -τ)) := by
    calc ‖V1 - V2 + I * (H1 - H2)‖ ≤ ‖V1 - V2‖ + ‖I * (H1 - H2)‖ := norm_add_le _ _
      _ ≤ (‖V1‖ + ‖V2‖) + (‖H1‖ + ‖H2‖) := by
          gcongr
          · exact norm_sub_le _ _
          · rw [norm_mul, Complex.norm_I, one_mul]; exact norm_sub_le _ _
      _ ≤ _ := by gcongr
  calc (2 * π)⁻¹ * ‖V1 - V2 + I * (H1 - H2)‖
      ≤ (2 * π)⁻¹ * (K * (2 * π - α - α) + K * (2 * π - α - α) +
          (K * (τ - -τ) + K * (τ - -τ))) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ ≤ (2 * π)⁻¹ * ((4 * π + 4 * τ) * K) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [mul_nonneg hK0 hα0.le]
    _ = (4 * π + 4 * τ) / (2 * π) * (E₀ * Real.exp Gm) * T := by rw [hK]; ring

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.far_sector_core__sol := @SymBoolFunc.far_sector_core__sol
