-- Prove2me | solution 1 for QObliqueEig.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:45:05.197538+00:00
-- url     : https://prove2.me/submissions/4baf2262-0763-44e5-816e-16f32dc2834a

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core

set_option autoImplicit false

open scoped Matrix

open QObliqueEig

namespace L10Aux

variable {N : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The resolvent entry `z ↦ ((1 - z⁻¹ A)⁻¹)_{ij}`. -/
noncomputable def res (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) (z : ℂ) : ℂ :=
  ((1 - z⁻¹ • A)⁻¹) i j

lemma isUnit_one_sub (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (hz0 : z ≠ 0)
    (hz : z ∉ spectrum ℂ A) : IsUnit ((1 : Matrix (Fin N) (Fin N) ℂ) - z⁻¹ • A) := by
  rw [spectrum.mem_iff, not_not] at hz
  have e : (1 : Matrix (Fin N) (Fin N) ℂ) - z⁻¹ • A =
      (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) z⁻¹) * (algebraMap ℂ _ z - A) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mul_sub, smul_mul_assoc,
      one_mul, smul_smul, inv_mul_cancel₀ hz0, one_smul, smul_one_mul]
  rw [e]
  exact (IsUnit.map _ (isUnit_iff_ne_zero.mpr (inv_ne_zero hz0))).mul hz

/-- Entry evaluation as a continuous linear map. -/
noncomputable def entryCLM (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma diffAt_res (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) (z : ℂ) (hz0 : z ≠ 0)
    (hz : z ∉ spectrum ℂ A) : DifferentiableAt ℂ (res A i j) z := by
  have hu := isUnit_one_sub A z hz0 hz
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (1 : Matrix (Fin N) (Fin N) ℂ) - w⁻¹ • A) z :=
    (differentiableAt_const _).sub ((differentiableAt_inv hz0).smul_const A)
  have h2 : DifferentiableAt ℂ
      ((Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) ∘
        fun w : ℂ => (1 : Matrix (Fin N) (Fin N) ℂ) - w⁻¹ • A) z :=
    DifferentiableAt.comp z (differentiableAt_inverse hu) h1
  have h3 := (entryCLM (N := N) i j).differentiableAt.comp z h2
  have e : res A i j = (entryCLM (N := N) i j) ∘
      ((Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) ∘
        fun w : ℂ => (1 : Matrix (Fin N) (Fin N) ℂ) - w⁻¹ • A) := by
    funext w
    simp only [res, Function.comp, Matrix.nonsing_inv_eq_ringInverse]
    rfl
  rw [e]
  exact h3

lemma exists_annulus (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) :
    ∃ r R : ℝ, 0 < r ∧ r < 1 ∧ 1 < R ∧
      ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R → z ∉ spectrum ℂ A := by
  have hfin := Matrix.finite_spectrum A
  set T : Finset ℝ := hfin.toFinset.image (fun μ => ‖μ‖) with hT
  set a := (insert (1 / 2 : ℝ) (T.filter (· < 1))).max' (Finset.insert_nonempty _ _) with ha
  set b := (insert (2 : ℝ) (T.filter (1 < ·))).min' (Finset.insert_nonempty _ _) with hb
  have ha1 : a < 1 := by
    rw [ha, Finset.max'_lt_iff]
    intro y hy
    rw [Finset.mem_insert, Finset.mem_filter] at hy
    rcases hy with rfl | ⟨_, h⟩
    · norm_num
    · exact h
  have hb1 : 1 < b := by
    rw [hb, Finset.lt_min'_iff]
    intro y hy
    rw [Finset.mem_insert, Finset.mem_filter] at hy
    rcases hy with rfl | ⟨_, h⟩
    · norm_num
    · exact h
  have ha0 : 1 / 2 ≤ a := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  refine ⟨(a + 1) / 2, (1 + b) / 2, by linarith, by linarith, by linarith, ?_⟩
  intro z h1 h2 hz
  have hzT : ‖z‖ ∈ T := Finset.mem_image.mpr ⟨z, hfin.mem_toFinset.mpr hz, rfl⟩
  rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
  · have : ‖z‖ ≤ a := Finset.le_max' _ _
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzT, hlt⟩))
    linarith
  · exact hA z heq hz
  · have : b ≤ ‖z‖ := Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzT, hgt⟩))
    linarith

/-- The Fourier coefficient as a contour integral over the unit circle. -/
lemma fourierRes_eq_circle (A : Matrix (Fin N) (Fin N) ℂ) (k : ℤ) (i j : Fin N) :
    fourierRes A k i j =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ z in C(0, 1), z ^ (k - 1) * res A i j z := by
  unfold fourierRes circleIntegral
  have hint : ∀ θ : ℝ, deriv (circleMap 0 1) θ • ((circleMap 0 1 θ) ^ (k - 1) *
      res A i j (circleMap 0 1 θ)) = Complex.I * (Complex.exp ((k : ℂ) * θ * Complex.I) *
        (1 - Complex.exp (-((θ : ℂ) * Complex.I)) • A)⁻¹ i j) := by
    intro θ
    rw [deriv_circleMap]
    have hc : circleMap 0 1 θ = Complex.exp (θ * Complex.I) := by simp [circleMap]
    rw [hc, smul_eq_mul]
    have hne : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hz : Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I) ^ (k - 1) =
        Complex.exp ((k : ℂ) * θ * Complex.I) := by
      rw [← zpow_one_add₀ hne, add_sub_cancel, ← Complex.exp_int_mul]
      ring_nf
    have hinv : (Complex.exp (θ * Complex.I))⁻¹ = Complex.exp (-((θ : ℂ) * Complex.I)) := by
      rw [Complex.exp_neg]
    simp only [res, hinv]
    rw [← hz]
    ring
  simp_rw [hint]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp


lemma diffAt_g (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) (k : ℤ) (z : ℂ) (hz0 : z ≠ 0)
    (hz : z ∉ spectrum ℂ A) : DifferentiableAt ℂ (fun w : ℂ => w ^ (k - 1) * res A i j w) z :=
  ((differentiableAt_zpow).mpr (Or.inl hz0)).mul (diffAt_res A i j z hz0 hz)

lemma circle_shift (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) (k : ℤ) (ρ₁ ρ₂ : ℝ) (h0 : 0 < ρ₁)
    (hle : ρ₁ ≤ ρ₂) (hann : ∀ z : ℂ, ρ₁ ≤ ‖z‖ → ‖z‖ ≤ ρ₂ → z ∉ spectrum ℂ A) :
    (∮ z in C(0, ρ₂), z ^ (k - 1) * res A i j z) = ∮ z in C(0, ρ₁), z ^ (k - 1) * res A i j z := by
  have hd : ∀ z : ℂ, ρ₁ ≤ ‖z‖ → ‖z‖ ≤ ρ₂ →
      DifferentiableAt ℂ (fun w : ℂ => w ^ (k - 1) * res A i j w) z := by
    intro z h1 h2
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at h1; linarith
    exact diffAt_g A i j k z hz0 (hann z h1 h2)
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable h0 hle Set.countable_empty
    ?_ ?_
  · intro z hz
    rw [Set.mem_diff, Metric.mem_closedBall, Metric.mem_ball] at hz
    simp only [dist_zero_right, not_lt] at hz
    exact (hd z hz.2 hz.1).continuousAt.continuousWithinAt
  · intro z hz
    rw [Set.diff_empty, Set.mem_diff, Metric.mem_ball, Metric.mem_closedBall] at hz
    simp only [dist_zero_right, not_le] at hz
    exact hd z hz.2.le hz.1.le

lemma fourier_bound (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) (ρ : ℝ) (hρ : 0 < ρ)
    (hshift : ∀ k : ℤ, (∮ z in C(0, 1), z ^ (k - 1) * res A i j z) =
      ∮ z in C(0, ρ), z ^ (k - 1) * res A i j z)
    (hspec : ∀ z : ℂ, ‖z‖ = ρ → z ∉ spectrum ℂ A) :
    ∃ C : ℝ, ∀ k : ℤ, ‖fourierRes A k i j‖ ≤ C * ρ ^ k := by
  have hcont : ContinuousOn (res A i j) (Metric.sphere (0 : ℂ) ρ) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
    exact (diffAt_res A i j z hz0 (hspec z hz)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn hcont
  refine ⟨C, fun k => ?_⟩
  rw [fourierRes_eq_circle, hshift k, norm_mul]
  have hb : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖z ^ (k - 1) * res A i j z‖ ≤ ρ ^ (k - 1) * C := by
    intro z hz
    rw [norm_mul, norm_zpow]
    have hz' : ‖z‖ = ρ := by rwa [mem_sphere_zero_iff_norm] at hz
    rw [hz']
    exact mul_le_mul_of_nonneg_left (hC z hz) (by positivity)
  have hI := circleIntegral.norm_integral_le_of_norm_le_const hρ.le hb
  have hn : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  rw [hn]
  have hpi : 0 < 2 * Real.pi := by positivity
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, ρ), z ^ (k - 1) * res A i j z‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ρ * (ρ ^ (k - 1) * C)) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = C * (ρ * ρ ^ (k - 1)) := by field_simp
    _ = C * ρ ^ k := by
        rw [← zpow_one_add₀ hρ.ne', add_sub_cancel]

lemma summable_fourier (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (i j : Fin N) :
    Summable (fun k : ℤ => fourierRes A k i j) := by
  obtain ⟨r, R, hr0, hr1, hR1, hann⟩ := exists_annulus A hA
  obtain ⟨C₁, hC₁⟩ := fourier_bound A i j r hr0
    (fun k => circle_shift A i j k r 1 hr0 hr1.le (fun z h1 h2 => hann z h1 (by linarith)))
    (fun z hz => hann z hz.ge (by linarith))
  obtain ⟨C₂, hC₂⟩ := fourier_bound A i j R (by linarith)
    (fun k => (circle_shift A i j k 1 R one_pos hR1.le
      (fun z h1 h2 => hann z (by linarith) h2)).symm)
    (fun z hz => hann z (by linarith) hz.le)
  apply Summable.of_nat_of_neg_add_one
  · refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0.le hr1).mul_left C₁) ?_
    intro k
    have := hC₁ k
    rw [zpow_natCast] at this
    exact this
  · have hRi : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR1
    have hRi0 : 0 ≤ R⁻¹ := by positivity
    refine Summable.of_norm_bounded
      (((summable_geometric_of_lt_one hRi0 hRi).mul_left (C₂ * R⁻¹))) ?_
    intro k
    have := hC₂ (-((k : ℤ) + 1))
    have e : R ^ (-((k : ℤ) + 1)) = R⁻¹ * R⁻¹ ^ k := by
      rw [zpow_neg, ← inv_zpow, zpow_add₀ (inv_ne_zero (by linarith)), zpow_natCast, zpow_one]
      ring
    rw [e] at this
    calc ‖fourierRes A (-((k : ℤ) + 1)) i j‖ ≤ C₂ * (R⁻¹ * R⁻¹ ^ k) := this
      _ = C₂ * R⁻¹ * R⁻¹ ^ k := by ring


/-- The resolvent entry along the unit circle. -/
noncomputable def Fθ (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) (θ : ℝ) : ℂ :=
  ((1 - Complex.exp (-((θ : ℂ) * Complex.I)) • A)⁻¹) i j

lemma Fθ_eq (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) (θ : ℝ) :
    Fθ A i j θ = res A i j (Complex.exp (θ * Complex.I)) := by
  simp [Fθ, res, Complex.exp_neg]

lemma cont_Fθ (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (i j : Fin N) :
    Continuous (Fθ A i j) := by
  have e : Fθ A i j = res A i j ∘ (fun θ : ℝ => Complex.exp (θ * Complex.I)) :=
    funext (Fθ_eq A i j)
  rw [e]
  apply continuous_iff_continuousAt.mpr
  intro θ
  apply ContinuousAt.comp
  · have hn : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    exact (diffAt_res A i j _ (Complex.exp_ne_zero _) (hA _ hn)).continuousAt
  · exact (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).continuousAt

lemma fourier_inv (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (i j : Fin N) (θ : ℝ)
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    HasSum (fun k : ℤ => fourierRes A k i j * Complex.exp (-(k : ℂ) * θ * Complex.I))
      (Fθ A i j θ) := by
  haveI hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hper : Fθ A i j 0 = Fθ A i j (0 + 2 * Real.pi) := by
    simp only [Fθ, zero_add]
    congr 3
    rw [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero]
    have : -((((2 * Real.pi : ℝ)) : ℂ) * Complex.I) = -(2 * Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  let Fc : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.liftIco (2 * Real.pi) 0 (Fθ A i j),
      AddCircle.liftIco_continuous hper (cont_Fθ A hA i j).continuousOn⟩
  have hcoef : ∀ n : ℤ, fourierCoeff Fc n = fourierRes A (-n) i j := by
    intro n
    have h1 := fourierCoeff_liftIco_eq (T := 2 * Real.pi) (a := 0) (Fθ A i j) n
    have h2 : fourierCoeff Fc n = fourierCoeff (AddCircle.liftIco (2 * Real.pi) 0 (Fθ A i j)) n := rfl
    rw [h2, h1, fourierCoeffOn_eq_integral]
    unfold fourierRes
    have hint : (∫ x in (0 : ℝ)..0 + 2 * Real.pi,
        fourier (-n) (x : AddCircle (0 + 2 * Real.pi - 0)) • Fθ A i j x) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (((-n : ℤ) : ℂ) * θ * Complex.I) *
          (1 - Complex.exp (-((θ : ℂ) * Complex.I)) • A)⁻¹ i j := by
      rw [zero_add]
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      simp only [fourier_coe_apply, Fθ, smul_eq_mul]
      congr 2
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
      ring
    rw [hint, Complex.real_smul]
    push_cast
    ring
  have hsum : Summable (fourierCoeff Fc) := by
    have h := (summable_fourier A hA i j).comp_injective neg_injective
    have e : fourierCoeff Fc = (fun k : ℤ => fourierRes A k i j) ∘ Neg.neg := by
      funext n
      simp [hcoef]
    rw [e]
    exact h
  have h := has_pointwise_sum_fourier_series_of_summable hsum (θ : AddCircle (2 * Real.pi))
  have hval : Fc (θ : AddCircle (2 * Real.pi)) = Fθ A i j θ :=
    AddCircle.liftIco_coe_apply (a := 0) (p := 2 * Real.pi) (f := Fθ A i j)
      (by rw [zero_add]; exact hθ)
  rw [hval] at h
  rw [← (Equiv.neg ℤ).hasSum_iff] at h
  convert h using 1
  funext k
  simp only [Function.comp, Equiv.neg_apply, hcoef, neg_neg, smul_eq_mul, fourier_coe_apply]
  congr 1
  congr 1
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

end L10Aux

namespace L11Aux

open L10Aux

variable {N : ℕ}

/-- `G(θ) = (1 - e^{-iθ} A)⁻¹`. -/
noncomputable def G (A : Matrix (Fin N) (Fin N) ℂ) (θ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 - Complex.exp (-((θ : ℂ) * Complex.I)) • A)⁻¹

lemma isUnit_X (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (θ : ℝ) :
    IsUnit ((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.exp (-((θ : ℂ) * Complex.I)) • A) := by
  have h := isUnit_one_sub A (Complex.exp (θ * Complex.I)) (Complex.exp_ne_zero _)
    (hA _ (Complex.norm_exp_ofReal_mul_I θ))
  rwa [← Complex.exp_neg] at h

lemma X_mul_G (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (θ : ℝ) :
    ((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.exp (-((θ : ℂ) * Complex.I)) • A) * G A θ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_X A hA θ))

lemma G_mul_X (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (θ : ℝ) :
    G A θ * ((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.exp (-((θ : ℂ) * Complex.I)) • A) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_X A hA θ))

lemma cont_G (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (i j : Fin N) :
    Continuous (fun θ : ℝ => G A θ i j) := cont_Fθ A hA i j

lemma cont_term (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (k : ℤ) (M : Matrix (Fin N) (Fin N) ℂ)
    (i l j : Fin N) :
    Continuous (fun θ : ℝ => M i l * (Complex.exp ((k : ℂ) * θ * Complex.I) * G A θ l j)) := by
  refine continuous_const.mul ((Complex.continuous_exp.comp ?_).mul (cont_G A hA l j))
  exact (continuous_const.mul Complex.continuous_ofReal).mul continuous_const

lemma cont_term' (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (k : ℤ)
    (M : Matrix (Fin N) (Fin N) ℂ) (i l j : Fin N) :
    Continuous (fun θ : ℝ => (Complex.exp ((k : ℂ) * θ * Complex.I) * G A θ i l) * M l j) := by
  refine ((Complex.continuous_exp.comp ?_).mul (cont_G A hA i l)).mul continuous_const
  exact (continuous_const.mul Complex.continuous_ofReal).mul continuous_const

lemma fourierRes_apply (A : Matrix (Fin N) (Fin N) ℂ) (k : ℤ) (i j : Fin N) :
    fourierRes A k i j = (1 / (2 * (Real.pi : ℂ))) *
      ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((k : ℂ) * θ * Complex.I) * G A θ i j := rfl

/-- Left multiplication commutes with the Fourier coefficient integral. -/
lemma mul_fourierRes (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (M : Matrix (Fin N) (Fin N) ℂ)
    (k : ℤ) (i j : Fin N) :
    (M * fourierRes A k) i j = (1 / (2 * (Real.pi : ℂ))) *
      ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((k : ℂ) * θ * Complex.I) * (M * G A θ) i j := by
  rw [Matrix.mul_apply]
  simp_rw [fourierRes_apply]
  have h : ∀ l, M i l * ((1 / (2 * (Real.pi : ℂ))) *
      ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((k : ℂ) * θ * Complex.I) * G A θ l j) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ θ in (0 : ℝ)..2 * Real.pi,
        M i l * (Complex.exp ((k : ℂ) * θ * Complex.I) * G A θ l j) := by
    intro l
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [Finset.sum_congr rfl (fun l _ => h l), ← Finset.mul_sum,
    ← intervalIntegral.integral_finsetSum (fun l _ => (cont_term A hA k M i l j).intervalIntegrable _ _)]
  congr 1
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  simp only [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

lemma fourierRes_mul (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (M : Matrix (Fin N) (Fin N) ℂ)
    (k : ℤ) (i j : Fin N) :
    (fourierRes A k * M) i j = (1 / (2 * (Real.pi : ℂ))) *
      ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((k : ℂ) * θ * Complex.I) * (G A θ * M) i j := by
  rw [Matrix.mul_apply]
  simp_rw [fourierRes_apply]
  have h : ∀ l, ((1 / (2 * (Real.pi : ℂ))) *
      ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((k : ℂ) * θ * Complex.I) * G A θ i l) * M l j =
      (1 / (2 * (Real.pi : ℂ))) * ∫ θ in (0 : ℝ)..2 * Real.pi,
        (Complex.exp ((k : ℂ) * θ * Complex.I) * G A θ i l) * M l j := by
    intro l
    rw [intervalIntegral.integral_mul_const]
    ring
  rw [Finset.sum_congr rfl (fun l _ => h l), ← Finset.mul_sum,
    ← intervalIntegral.integral_finsetSum (fun l _ => (cont_term' A hA k M i l j).intervalIntegrable _ _)]
  congr 1
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  simp only [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring


lemma integral_exp_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((k : ℂ) * θ * Complex.I) =
      if k = 0 then 2 * (Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hc : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    have e : ∀ θ : ℝ, Complex.exp ((k : ℂ) * θ * Complex.I) =
        Complex.exp ((k : ℂ) * Complex.I * θ) := fun θ => by ring_nf
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        k * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]
    simp

lemma recursion (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (k : ℤ) :
    fourierRes A k - A * fourierRes A (k - 1) = if k = 0 then 1 else 0 := by
  ext i j
  rw [Matrix.sub_apply, mul_fourierRes A hA, fourierRes_apply, ← mul_sub,
    ← intervalIntegral.integral_sub]
  · have hpt : ∀ θ : ℝ, Complex.exp ((k : ℂ) * θ * Complex.I) * G A θ i j -
        Complex.exp (((k - 1 : ℤ) : ℂ) * θ * Complex.I) * (A * G A θ) i j =
        Complex.exp ((k : ℂ) * θ * Complex.I) * (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
      intro θ
      have hX := X_mul_G A hA θ
      have h1 : (((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.exp (-((θ : ℂ) * Complex.I)) • A) *
          G A θ) i j = G A θ i j - Complex.exp (-((θ : ℂ) * Complex.I)) * (A * G A θ) i j := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul]
      rw [hX] at h1
      rw [h1]
      have h2 : Complex.exp (((k - 1 : ℤ) : ℂ) * θ * Complex.I) =
          Complex.exp ((k : ℂ) * θ * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [h2]
      ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_mul_const, integral_exp_int]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    split_ifs with hk
    · field_simp
    · simp
  · exact ((Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
      continuous_const)).mul (cont_G A hA i j)).intervalIntegrable _ _
  · have hc : Continuous (fun θ : ℝ => (A * G A θ) i j) := by
      simp only [Matrix.mul_apply]
      exact continuous_finset_sum _ (fun l _ => continuous_const.mul (cont_G A hA l j))
    exact ((Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
      continuous_const)).mul hc).intervalIntegrable _ _

lemma commute_fourierRes (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A)
    (M : Matrix (Fin N) (Fin N) ℂ) (hM : M * A = A * M) (k : ℤ) :
    M * fourierRes A k = fourierRes A k * M := by
  ext i j
  rw [mul_fourierRes A hA, fourierRes_mul A hA]
  congr 1
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  have hMX : M * ((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.exp (-((θ : ℂ) * Complex.I)) • A) =
      ((1 : Matrix (Fin N) (Fin N) ℂ) - Complex.exp (-((θ : ℂ) * Complex.I)) • A) * M := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, hM]
  have hMG : M * G A θ = G A θ * M := by
    calc M * G A θ = (G A θ * ((1 : Matrix (Fin N) (Fin N) ℂ) -
          Complex.exp (-((θ : ℂ) * Complex.I)) • A)) * M * G A θ := by
          rw [G_mul_X A hA θ, Matrix.one_mul]
      _ = G A θ * (M * ((1 : Matrix (Fin N) (Fin N) ℂ) -
          Complex.exp (-((θ : ℂ) * Complex.I)) • A)) * G A θ := by
          rw [hMX]; simp only [Matrix.mul_assoc]
      _ = G A θ * M := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, X_mul_G A hA θ, Matrix.mul_one]
  rw [hMG]

lemma fourierRes_zero (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) :
    fourierRes A 0 = rieszCircle A := by
  ext i j
  rw [fourierRes_eq_circle]
  unfold rieszCircle
  congr 1
  apply circleIntegral.integral_congr zero_le_one
  intro z hz
  rw [mem_sphere_zero_iff_norm] at hz
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
  have hu := isUnit_one_sub A z hz0 (hA z hz)
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have e : (z • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹ = z⁻¹ • (1 - z⁻¹ • A)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    have : z • (1 : Matrix (Fin N) (Fin N) ℂ) - A = z • (1 - z⁻¹ • A) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hz0, one_smul]
    rw [this, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hz0, one_smul,
      Matrix.nonsing_inv_mul _ hdet]
  simp only [res]
  rw [e, Matrix.smul_apply, smul_eq_mul, zero_sub, zpow_neg_one]

end L11Aux

namespace T1Aux

open L10Aux L11Aux

variable {N : ℕ}

theorem riesz_facts (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) :
    A * rieszCircle A = rieszCircle A * A ∧ rieszCircle A * rieszCircle A = rieszCircle A ∧
    outInv A (rieszCircle A) * A = 1 - rieszCircle A ∧ A * outInv A (rieszCircle A) = 1 - rieszCircle A ∧
    rieszCircle A * outInv A (rieszCircle A) = 0 ∧ outInv A (rieszCircle A) * rieszCircle A = 0 := by
  set C : ℤ → Matrix (Fin N) (Fin N) ℂ := fun k => fourierRes A k with hCdef
  set P := rieszCircle A with hPdef
  have hC0 : C 0 = P := fourierRes_zero A hA
  have hrec : ∀ k : ℤ, C k - A * C (k - 1) = if k = 0 then 1 else 0 := recursion A hA
  have hpos : ∀ k : ℕ, C k = A ^ k * P := by
    intro k
    induction k with
    | zero => simp [hC0]
    | succ k ih =>
      have h := hrec ((k : ℤ) + 1)
      rw [if_neg (by omega), add_sub_cancel_right] at h
      have h' : C ((k + 1 : ℕ) : ℤ) = A * C k := by
        push_cast
        exact sub_eq_zero.mp h
      rw [h', ih, ← Matrix.mul_assoc, ← pow_succ']
  have hAP : A * P = P * A := by
    have := commute_fourierRes A hA A rfl 0
    rw [← hC0]
    exact this
  have hnegrec : ∀ k : ℤ, k ≠ 0 → C k = A * C (k - 1) := by
    intro k hk
    have h := hrec k
    rw [if_neg hk] at h
    exact sub_eq_zero.mp h
  have hC1 : A * C (-1) = P - 1 := by
    have h := hrec 0
    rw [if_pos rfl, zero_sub, hC0] at h
    rw [← h]
    abel
  have hiter : ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, C (-(k : ℤ)) = A ^ j * C (-(k : ℤ) - j) := by
    intro k hk j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ih, hnegrec (-(k : ℤ) - j) (by omega), ← Matrix.mul_assoc, ← pow_succ]
      congr 2
      push_cast
      ring
  have hdec1 : ∀ a b, Filter.Tendsto (fun j : ℕ => C j a b) Filter.atTop (nhds 0) := by
    intro a b
    have hs := summable_fourier A hA a b
    exact (hs.comp_injective Nat.cast_injective).tendsto_atTop_zero
  have hdec2 : ∀ (k : ℤ) a b,
      Filter.Tendsto (fun j : ℕ => C (k - j) a b) Filter.atTop (nhds 0) := by
    intro k a b
    have hs := summable_fourier A hA a b
    have hinj : Function.Injective (fun j : ℕ => k - (j : ℤ)) := by
      intro j₁ j₂ h
      simp only at h
      omega
    exact (hs.comp_injective hinj).tendsto_atTop_zero
  have hY : ∀ k : ℕ, 1 ≤ k → P * C (-(k : ℤ)) = 0 := by
    intro k hk
    have hcommPow : ∀ j : ℕ, P * A ^ j = A ^ j * P := fun j =>
      ((Commute.pow_left (show Commute A P from hAP) j).eq).symm
    have hform : ∀ j : ℕ, P * C (-(k : ℤ)) = C j * C (-(k : ℤ) - j) := by
      intro j
      rw [hiter k hk j, ← Matrix.mul_assoc, hcommPow j, hpos j]
    ext a b
    have hlim : Filter.Tendsto (fun j : ℕ => (C j * C (-(k : ℤ) - j)) a b) Filter.atTop
        (nhds 0) := by
      simp only [Matrix.mul_apply]
      have := tendsto_finset_sum (Finset.univ : Finset (Fin N))
        (fun l _ => (hdec1 a l).mul (hdec2 (-(k : ℤ)) l b))
      simpa using this
    have hconst : (fun j : ℕ => (C j * C (-(k : ℤ) - j)) a b) =
        fun _ => (P * C (-(k : ℤ))) a b := by
      funext j
      rw [hform j]
    rw [hconst] at hlim
    rw [Matrix.zero_apply]
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have hY1 : P * C (-1) = 0 := by
    have := hY 1 le_rfl
    simpa using this
  have hPP : P * P = P := by
    have h : P * (A * C (-1)) = P * (P - 1) := by rw [hC1]
    rw [← Matrix.mul_assoc, ← hAP, Matrix.mul_assoc, hY1, Matrix.mul_zero, Matrix.mul_sub,
      Matrix.mul_one] at h
    exact (sub_eq_zero.mp h.symm)
  have hCP : ∀ k, C k * P = P * C k := fun k => (commute_fourierRes A hA P hAP.symm k).symm
  set M : Matrix (Fin N) (Fin N) ℂ := A * (1 - P) + P with hMdef
  have hMinv : M * (P - C (-1)) = 1 := by
    have e : M * (P - C (-1)) = A * P - A * (P * P) - A * C (-1) + A * (P * C (-1)) + P * P -
        P * C (-1) := by
      rw [hMdef]
      noncomm_ring
    rw [e, hPP, hY1, hC1]
    noncomm_ring
  have hMi : M⁻¹ = P - C (-1) := Matrix.inv_eq_right_inv hMinv
  have hB : outInv A P = -C (-1) := by
    unfold outInv
    rw [← hMdef, hMi, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_one, hPP, hCP, hY1]
    abel
  have hBA : outInv A P * A = 1 - P := by
    rw [hB, Matrix.neg_mul, ← commute_fourierRes A hA A rfl (-1)]
    show -(A * C (-1)) = 1 - P
    rw [hC1]
    abel
  refine ⟨hAP, hPP, hBA, ?_, ?_, ?_⟩
  · rw [hB, Matrix.mul_neg, hC1]; abel
  · rw [hB, Matrix.mul_neg, hY1, neg_zero]
  · rw [hB, Matrix.neg_mul, hCP, hY1, neg_zero]

lemma isUnit_one_sub_pow (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (n : ℕ) (hn : 1 ≤ n) :
    IsUnit ((1 : Matrix (Fin N) (Fin N) ℂ) - A ^ n) := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    exact isUnit_of_subsingleton _
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hne : (spectrum ℂ A).Nonempty := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A
  have hmap := spectrum.map_pow_of_nonempty hne n
  have h1 : (1 : ℂ) ∉ spectrum ℂ (A ^ n) := by
    rw [hmap]
    rintro ⟨μ, hμ, hμn⟩
    have hnorm : ‖μ‖ = 1 := by
      have := congrArg (fun z : ℂ => ‖z‖) hμn
      simp only [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg μ) (by omega)).mp this
    exact hA μ hnorm hμ
  rw [spectrum.notMem_iff] at h1
  simpa using h1

lemma omega_prim (n : ℕ) (hn : 1 ≤ n) : IsPrimitiveRoot (omega n) n := by
  unfold omega
  exact Complex.isPrimitiveRoot_exp n (by omega)

lemma inv_formula (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (n : ℕ) (hn : 1 ≤ n) (x : ℂ)
    (hx : x ^ n = 1) :
    (1 - x • A)⁻¹ = (∑ i ∈ Finset.range n, (x • A) ^ i) * (1 - A ^ n)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.mul_assoc, mul_neg_geom_sum, smul_pow, hx, one_smul]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_pow A hA n hn))

lemma char_sum (n : ℕ) (hn : 1 ≤ n) (i m : ℕ) (hi : i < n) (hm : m < n) :
    ∑ j : Fin n, omega n ^ ((j : ℤ) * (m : ℤ)) * (omega n ^ (-(j : ℤ))) ^ i =
      if i = m then (n : ℂ) else 0 := by
  have hw := omega_prim n hn
  have hw0 : omega n ≠ 0 := hw.ne_zero (by omega)
  have e : ∀ j : Fin n, omega n ^ ((j : ℤ) * (m : ℤ)) * (omega n ^ (-(j : ℤ))) ^ i =
      (omega n ^ ((m : ℤ) - (i : ℤ))) ^ (j : ℕ) := by
    intro j
    rw [← zpow_natCast (omega n ^ (-(j : ℤ))) i, ← zpow_mul, ← zpow_add₀ hw0,
      ← zpow_natCast (omega n ^ ((m : ℤ) - (i : ℤ))) (j : ℕ), ← zpow_mul]
    congr 1
    ring
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun j => (omega n ^ ((m : ℤ) - (i : ℤ))) ^ j) n]
  split_ifs with h
  · subst h
    simp
  · have hζ : omega n ^ ((m : ℤ) - (i : ℤ)) ≠ 1 := by
      intro h1
      rw [hw.zpow_eq_one_iff_dvd] at h1
      obtain ⟨c, hc⟩ := h1
      have : c = 0 := by
        rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
        · nlinarith
        · exact hc0
        · nlinarith
      subst this
      omega
    rw [geom_sum_eq hζ n]
    have hpow : (omega n ^ ((m : ℤ) - (i : ℤ))) ^ n = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hw.pow_eq_one, one_zpow]
    rw [hpow, sub_self, zero_div]

lemma dft_closed (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (n m : ℕ) (hm : m < n) :
    dftRes A n m = A ^ m * (1 - A ^ n)⁻¹ := by
  have hn : 1 ≤ n := by omega
  have hw := omega_prim n hn
  have hw0 : omega n ≠ 0 := hw.ne_zero (by omega)
  have hxn : ∀ j : Fin n, (omega n ^ (-(j : ℤ))) ^ n = 1 := by
    intro j
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hw.pow_eq_one, one_zpow]
  unfold dftRes
  rw [Finset.sum_congr rfl (fun j _ => by rw [inv_formula A hA n hn _ (hxn j)])]
  simp_rw [smul_pow, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [Finset.sum_congr rfl (fun i hi => by
    rw [← Finset.mul_sum, char_sum n hn i m (Finset.mem_range.mp hi) hm])]
  rw [Finset.sum_eq_single m (fun i _ hi => by rw [if_neg hi, mul_zero, zero_smul])
    (fun h => absurd (Finset.mem_range.mpr hm) h), if_pos rfl,
    inv_mul_cancel₀ (by exact_mod_cast (show n ≠ 0 by omega)), one_smul]

lemma comm_inv_of (X Y U : Matrix (Fin N) (Fin N) ℂ) (h1 : X * U = 1) (h2 : U * X = 1)
    (hXY : X * Y = Y * X) : U * Y = Y * U := by
  calc U * Y = U * Y * (X * U) := by rw [h1, Matrix.mul_one]
    _ = U * (Y * X) * U := by simp only [Matrix.mul_assoc]
    _ = U * (X * Y) * U := by rw [hXY]
    _ = (U * X) * Y * U := by simp only [Matrix.mul_assoc]
    _ = Y * U := by rw [h2, Matrix.one_mul]

theorem main (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (n m : ℕ) (hm : m < n) :
    IsUnit (1 - (A * rieszCircle A) ^ n) ∧
    IsUnit (1 - outInv A (rieszCircle A) ^ n) ∧
    dftRes A n m =
      (A * rieszCircle A) ^ m * (1 - (A * rieszCircle A) ^ n)⁻¹ * rieszCircle A -
        outInv A (rieszCircle A) ^ (n - m) * (1 - outInv A (rieszCircle A) ^ n)⁻¹ *
          (1 - rieszCircle A) := by
  obtain ⟨hAP, hPP, hBA, hAB, hPB, hBP⟩ := riesz_facts A hA
  set P := rieszCircle A with hPdef
  set B := outInv A P with hBdef
  have hn : 1 ≤ n := by omega
  set U := (1 - A ^ n)⁻¹ with hUdef
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_pow A hA n hn)
  have hU1 : (1 - A ^ n) * U = 1 := Matrix.mul_nonsing_inv _ hdet
  have hU2 : U * (1 - A ^ n) = 1 := Matrix.nonsing_inv_mul _ hdet
  have cAP : Commute A P := hAP
  have cAnP : Commute (A ^ n) P := cAP.pow_left n
  have hUP : U * P = P * U := comm_inv_of (1 - A ^ n) P U hU1 hU2 (by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, cAnP.eq])
  have cBA : Commute B A := by
    show B * A = A * B
    rw [hBA, hAB]
  have cBAn : Commute B (A ^ n) := cBA.pow_right n
  have hBU : U * B = B * U := comm_inv_of (1 - A ^ n) B U hU1 hU2 (by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, cBAn.eq])
  have hUA : U * A = A * U := comm_inv_of (1 - A ^ n) A U hU1 hU2 (by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, ← pow_succ, ← pow_succ'])
  have hPk : ∀ k : ℕ, 1 ≤ k → P ^ k = P := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with h0 | hk'
      · subst h0; simp
      · rw [pow_succ, ih hk', hPP]
  have hAPk : ∀ k : ℕ, 1 ≤ k → (A * P) ^ k = A ^ k * P := by
    intro k hk
    rw [cAP.mul_pow, hPk k hk]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP]
    abel
  have hQk : ∀ k : ℕ, 1 ≤ k → (1 - P) ^ k = 1 - P := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with h0 | hk'
      · subst h0; simp
      · rw [pow_succ, ih hk', hQQ]
  have hBkAk : ∀ k : ℕ, 1 ≤ k → B ^ k * A ^ k = 1 - P := by
    intro k hk
    rw [← cBA.mul_pow, hBA, hQk k hk]
  have hBkP : ∀ k : ℕ, 1 ≤ k → B ^ k * P = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ, Matrix.mul_assoc, hBP, Matrix.mul_zero]
  have hPQ : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  -- inverse of 1 - (AP)^n
  have hinv1 : (1 - (A * P) ^ n) * (U * P + (1 - P)) = 1 := by
    rw [hAPk n hn]
    have e1 : A ^ n * P * (U * P) = A ^ n * U * P := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc P U P, ← hUP, Matrix.mul_assoc U P P, hPP,
        ← Matrix.mul_assoc]
    have e2 : A ^ n * P * (1 - P) = 0 := by rw [Matrix.mul_assoc, hPQ, Matrix.mul_zero]
    calc (1 - A ^ n * P) * (U * P + (1 - P))
        = U * P + (1 - P) - (A ^ n * P * (U * P) + A ^ n * P * (1 - P)) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add]
      _ = (1 - A ^ n) * U * P + (1 - P) := by
          rw [e1, e2, add_zero, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul]; abel
      _ = 1 := by rw [hU1, Matrix.one_mul]; abel
  -- inverse of 1 - B^n
  have hinv2 : (1 - B ^ n) * (P - U * A ^ n * (1 - P)) = 1 := by
    have e1 : B ^ n * (U * A ^ n * (1 - P)) = U * (1 - P) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (Commute.pow_left (show Commute B U from hBU.symm) n).eq,
        Matrix.mul_assoc U (B ^ n) (A ^ n), hBkAk n hn, Matrix.mul_assoc, hQQ]
    calc (1 - B ^ n) * (P - U * A ^ n * (1 - P))
        = P - U * A ^ n * (1 - P) - (B ^ n * P - B ^ n * (U * A ^ n * (1 - P))) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub (B ^ n) P (U * A ^ n * (1 - P))]
      _ = P + U * (1 - A ^ n) * (1 - P) := by
          rw [hBkP n hn, e1, Matrix.mul_sub U 1 (A ^ n), Matrix.mul_one, Matrix.sub_mul]; abel
      _ = 1 := by rw [hU2, Matrix.one_mul]; abel
  have hI1 : (1 - (A * P) ^ n)⁻¹ = U * P + (1 - P) := Matrix.inv_eq_right_inv hinv1
  have hI2 : (1 - B ^ n)⁻¹ = P - U * A ^ n * (1 - P) := Matrix.inv_eq_right_inv hinv2
  refine ⟨?_, ?_, ?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hinv1)
  · exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hinv2)
  · rw [dft_closed A hA n m hm, hI1, hI2]
    have p1 : (A * P) ^ m * (U * P + (1 - P)) * P = A ^ m * U * P := by
      have e : (U * P + (1 - P)) * P = U * P := by
        rw [Matrix.add_mul, Matrix.mul_assoc, hPP, hQP, add_zero]
      rw [Matrix.mul_assoc, e]
      rcases Nat.eq_zero_or_pos m with h0 | hm0
      · subst h0; simp
      · rw [hAPk m hm0, Matrix.mul_assoc, ← Matrix.mul_assoc P U P, ← hUP, Matrix.mul_assoc U P P, hPP,
          ← Matrix.mul_assoc]
    have cAmQ : A ^ m * (1 - P) = (1 - P) * A ^ m := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, (cAP.pow_left m).eq]
    have p2 : B ^ (n - m) * (P - U * A ^ n * (1 - P)) * (1 - P) = -(A ^ m * U * (1 - P)) := by
      have e : (P - U * A ^ n * (1 - P)) * (1 - P) = -(U * A ^ n * (1 - P)) := by
        rw [Matrix.sub_mul, hPQ, Matrix.mul_assoc (U * A ^ n), hQQ, zero_sub]
      have hsplit : A ^ n = A ^ (n - m) * A ^ m := by rw [← pow_add]; congr 1; omega
      rw [Matrix.mul_assoc, e, Matrix.mul_neg]
      congr 1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
        (Commute.pow_left (show Commute B U from hBU.symm) (n - m)).eq, hsplit,
        Matrix.mul_assoc U (B ^ (n - m)), ← Matrix.mul_assoc (B ^ (n - m)), hBkAk (n - m) (by omega),
        Matrix.mul_assoc, Matrix.mul_assoc, cAmQ, ← Matrix.mul_assoc (1 - P), hQQ,
        Matrix.mul_assoc, ← cAmQ, ← Matrix.mul_assoc, (Commute.pow_right (show Commute U A from hUA) m).eq,
        Matrix.mul_assoc]
    rw [p1, p2, sub_neg_eq_add, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.mul_add]
    rw [add_sub_cancel, Matrix.mul_one]

end T1Aux

theorem solution {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (n m : ℕ)
    (hm : m < n) :
    IsUnit (1 - (A * rieszCircle A) ^ n) ∧
    IsUnit (1 - outInv A (rieszCircle A) ^ n) ∧
    dftRes A n m =
      (A * rieszCircle A) ^ m * (1 - (A * rieszCircle A) ^ n)⁻¹ * rieszCircle A -
        outInv A (rieszCircle A) ^ (n - m) * (1 - outInv A (rieszCircle A) ^ n)⁻¹ *
          (1 - rieszCircle A) :=
  T1Aux.main A hA n m hm
