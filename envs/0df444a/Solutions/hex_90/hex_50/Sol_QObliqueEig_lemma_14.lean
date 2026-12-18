-- Prove2me | solution 1 for QObliqueEig.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:20:54.661484+00:00
-- url     : https://prove2.me/submissions/c4e6c439-8225-44f9-bd40-3ef58688806a

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core
import Theorems.hex_ec.hex_7c.Thm_QObliqueEig_lemma_8
import Theorems.hex_bc.hex_4b.Thm_QObliqueEig_lemma_10
import Theorems.hex_2a.hex_88.Thm_QObliqueEig_lemma_11
import Theorems.hex_3d.hex_ba.Thm_QObliqueEig_lemma_1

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


namespace P7Aux

open L10Aux L11Aux

variable {N : ℕ}

lemma proj_facts (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) :
    rieszCircle A * rieszCircle A = rieszCircle A ∧ A * rieszCircle A = rieszCircle A * A ∧
    ∃ B : Matrix (Fin N) (Fin N) ℂ, B * A = 1 - rieszCircle A ∧ A * B = 1 - rieszCircle A ∧
      B * rieszCircle A = 0 ∧ rieszCircle A * B = 0 := by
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
  refine ⟨hPP, hAP, -C (-1), ?_, ?_, ?_, ?_⟩
  · rw [Matrix.neg_mul, ← commute_fourierRes A hA A rfl (-1)]
    show -(A * C (-1)) = 1 - P
    rw [hC1]; abel
  · rw [Matrix.mul_neg, hC1]; abel
  · rw [Matrix.neg_mul, hCP, hY1, neg_zero]
  · rw [Matrix.mul_neg, hY1, neg_zero]


section HolCalc

lemma iteratedDeriv_poly (p : Polynomial ℂ) (k : ℕ) (μ : ℂ) :
    iteratedDeriv k (fun w => p.eval w) μ = (Polynomial.derivative^[k] p).eval μ := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have : deriv (fun w => p.eval w) = fun w => (Polynomial.derivative p).eval w := by
      funext w; exact Polynomial.deriv p
    rw [this, ih, Function.iterate_succ_apply]

/-- For a polynomial `g`, the Hermite-interpolation calculus gives `p(T)`. -/
lemma endFun_poly {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) (p : Polynomial ℂ) :
    endFun (fun w => p.eval w) T = Polynomial.aeval T p := by
  classical
  unfold endFun holCalc
  set m := Module.finrank ℂ V with hm
  have hex : ∃ p' : Polynomial ℂ, ∀ μ ∈ spectrum ℂ T, ∀ k < m,
      (Polynomial.derivative^[k] p').eval μ = iteratedDeriv k (fun w => p.eval w) μ :=
    ⟨p, fun μ _ k _ => (iteratedDeriv_poly p k μ).symm⟩
  rw [dif_pos hex]
  set p' := hex.choose with hp'def
  have hp' := hex.choose_spec
  set r := p' - p with hr
  have hroot : ∀ μ ∈ spectrum ℂ T, ∀ k < m, (Polynomial.derivative^[k] r).eval μ = 0 := by
    intro μ hμ k hk
    rw [hr, Polynomial.iterate_derivative_sub, Polynomial.eval_sub, hp' μ hμ k hk,
      iteratedDeriv_poly, sub_self]
  have hdvd : minpoly ℂ T ∣ r := by
    by_cases hr0 : r = 0
    · rw [hr0]; exact dvd_zero _
    have hmon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℂ) T)
    have hsplit : ((minpoly ℂ T).roots.map fun a => Polynomial.X - Polynomial.C a).prod =
        minpoly ℂ T :=
      Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
        IsAlgClosed.card_roots_eq_natDegree
    rw [← hsplit, Multiset.prod_X_sub_C_dvd_iff_le_roots hr0, Multiset.le_iff_count]
    intro μ
    rw [Polynomial.count_roots, Polynomial.count_roots]
    by_cases hμ : (minpoly ℂ T).rootMultiplicity μ = 0
    · rw [hμ]; exact Nat.zero_le _
    have hisroot : (minpoly ℂ T).IsRoot μ := by
      by_contra hc
      exact hμ (Polynomial.rootMultiplicity_eq_zero hc)
    have hspec : μ ∈ spectrum ℂ T :=
      Module.End.hasEigenvalue_iff_mem_spectrum.mp (Module.End.hasEigenvalue_iff_isRoot.mpr hisroot)
    have hle1 : (minpoly ℂ T).rootMultiplicity μ ≤ m := by
      have h1 : (minpoly ℂ T).rootMultiplicity μ ≤ (minpoly ℂ T).natDegree := by
        rw [← Polynomial.count_roots]
        exact (Multiset.count_le_card _ _).trans (Polynomial.card_roots' _)
      have h2 : (minpoly ℂ T).natDegree ≤ (LinearMap.charpoly T).natDegree :=
        Polynomial.natDegree_le_of_dvd (LinearMap.minpoly_dvd_charpoly T)
          (LinearMap.charpoly_monic T).ne_zero
      rw [LinearMap.charpoly_natDegree] at h2
      omega
    have hle2 : m ≤ r.rootMultiplicity μ := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · rw [h0]; exact Nat.zero_le _
      have := Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors
        (n := m - 1) hr0 (fun k hk => hroot μ hspec k (by omega))
        (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast (Nat.factorial_ne_zero _)))
      omega
    omega
  have h0 := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval ℂ T)
  rw [hr, map_sub, sub_eq_zero] at h0
  exact h0

end HolCalc


section Sub

lemma act_mul (M Q : Matrix (Fin N) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin N)) :
    Matrix.toEuclideanLin (M * Q) v = Matrix.toEuclideanLin M (Matrix.toEuclideanLin Q v) := by
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

lemma act_one (v : EuclideanSpace ℂ (Fin N)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℂ) v = v := by
  simp [Matrix.toLpLin_apply]

lemma act_sub (M Q : Matrix (Fin N) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin N)) :
    Matrix.toEuclideanLin (M - Q) v = Matrix.toEuclideanLin M v - Matrix.toEuclideanLin Q v := by
  rw [map_sub, LinearMap.sub_apply]

lemma act_le (M : Matrix (Fin N) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin N)) :
    ‖Matrix.toEuclideanLin M v‖ ≤ specNorm M * ‖v‖ :=
  (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)).le_opNorm v

lemma mem_in_iff (P : Matrix (Fin N) (Fin N) ℂ) (hPP : P * P = P) (x : EuclideanSpace ℂ (Fin N)) :
    x ∈ inSub P ↔ Matrix.toEuclideanLin P x = x := by
  unfold inSub rangeSub
  constructor
  · rintro ⟨v, rfl⟩
    rw [← act_mul, hPP]
  · intro h
    exact ⟨x, h⟩

lemma mem_out_iff (P : Matrix (Fin N) (Fin N) ℂ) (hPP : P * P = P) (x : EuclideanSpace ℂ (Fin N)) :
    x ∈ outSub P ↔ Matrix.toEuclideanLin P x = 0 := by
  unfold outSub rangeSub
  constructor
  · rintro ⟨v, rfl⟩
    rw [← act_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, map_zero, LinearMap.zero_apply]
  · intro h
    refine ⟨x, ?_⟩
    rw [act_sub, act_one, h, sub_zero]

lemma inv_in (A P : Matrix (Fin N) (Fin N) ℂ) (hPP : P * P = P) (hAP : A * P = P * A) :
    ∀ x ∈ inSub P, Matrix.toEuclideanLin A x ∈ inSub P := by
  intro x hx
  rw [mem_in_iff P hPP] at hx ⊢
  rw [← act_mul, ← hAP, act_mul, hx]

lemma inv_out (A P : Matrix (Fin N) (Fin N) ℂ) (hPP : P * P = P) (hAP : A * P = P * A) :
    ∀ x ∈ outSub P, Matrix.toEuclideanLin A x ∈ outSub P := by
  intro x hx
  rw [mem_out_iff P hPP] at hx ⊢
  rw [← act_mul, ← hAP, act_mul, hx, map_zero]

lemma inRestr_apply (A P : Matrix (Fin N) (Fin N) ℂ) (hPP : P * P = P) (hAP : A * P = P * A)
    (x : inSub P) : ((inRestr A P x : inSub P) : EuclideanSpace ℂ (Fin N)) =
      Matrix.toEuclideanLin A x := by
  unfold inRestr restrictEnd
  rw [dif_pos (inv_in A P hPP hAP)]
  rfl

lemma outRestr_apply (A P : Matrix (Fin N) (Fin N) ℂ) (hPP : P * P = P) (hAP : A * P = P * A)
    (x : outSub P) : ((outRestr A P x : outSub P) : EuclideanSpace ℂ (Fin N)) =
      Matrix.toEuclideanLin A x := by
  unfold outRestr restrictEnd
  rw [dif_pos (inv_out A P hPP hAP)]
  rfl

lemma outRestrInv_apply (A P B : Matrix (Fin N) (Fin N) ℂ) (hPP : P * P = P)
    (hAP : A * P = P * A) (hBA : B * A = 1 - P) (hAB : A * B = 1 - P) (hPB : P * B = 0)
    (x : outSub P) : ((outRestrInv A P x : outSub P) : EuclideanSpace ℂ (Fin N)) =
      Matrix.toEuclideanLin B x := by
  have hinvB : ∀ y ∈ outSub P, Matrix.toEuclideanLin B y ∈ outSub P := by
    intro y _
    rw [mem_out_iff P hPP, ← act_mul, hPB, map_zero, LinearMap.zero_apply]
  set Br : Module.End ℂ (outSub P) := (Matrix.toEuclideanLin B).restrict hinvB with hBr
  have hfix : ∀ y : outSub P, Matrix.toEuclideanLin (1 - P) (y : EuclideanSpace ℂ (Fin N)) = y := by
    intro y
    rw [act_sub, act_one, (mem_out_iff P hPP _).mp y.2, sub_zero]
  have h1 : outRestr A P * Br = 1 := by
    refine LinearMap.ext (fun y => Subtype.ext ?_)
    show ((outRestr A P (Br y) : outSub P) : EuclideanSpace ℂ (Fin N)) = (y : EuclideanSpace ℂ (Fin N))
    rw [outRestr_apply A P hPP hAP]
    show Matrix.toEuclideanLin A (Matrix.toEuclideanLin B y) = y
    rw [← act_mul, hAB, hfix]
  have h2 : Br * outRestr A P = 1 := by
    refine LinearMap.ext (fun y => Subtype.ext ?_)
    show Matrix.toEuclideanLin B ((outRestr A P y : outSub P) : EuclideanSpace ℂ (Fin N)) =
      (y : EuclideanSpace ℂ (Fin N))
    rw [outRestr_apply A P hPP hAP, ← act_mul, hBA, hfix]
  have hinv : outRestrInv A P = Br := by
    unfold outRestrInv
    have := Ring.inverse_unit (⟨outRestr A P, Br, h1, h2⟩ : (Module.End ℂ (outSub P))ˣ)
    simpa using this
  rw [hinv]
  rfl

end Sub


section Bound

lemma resolvent_bound (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A)
    (hP0 : rieszCircle A ≠ 0) (θ : ℝ) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hin : ∀ x ∈ inSub (rieszCircle A), ‖x‖ ≤
      α * ‖Matrix.toEuclideanLin (1 - Complex.exp (-((θ : ℂ) * Complex.I)) • A) x‖)
    (hout : ∀ x ∈ outSub (rieszCircle A), ‖x‖ ≤
      β * ‖Matrix.toEuclideanLin (1 - Complex.exp (-((θ : ℂ) * Complex.I)) • A) x‖) :
    specNorm ((1 - Complex.exp (-((θ : ℂ) * Complex.I)) • A)⁻¹) ≤
      (α + β) * specNorm (rieszCircle A) := by
  obtain ⟨hPP, hAP, -⟩ := proj_facts A hA
  set P := rieszCircle A with hPdef
  set X := (1 : Matrix (Fin N) (Fin N) ℂ) - Complex.exp (-((θ : ℂ) * Complex.I)) • A with hX
  set R := X⁻¹ with hRdef
  have hXR : X * R = 1 := L11Aux.X_mul_G A hA θ
  have hRX : R * X = 1 := L11Aux.G_mul_X A hA θ
  have hPX : P * X = X * P := by
    rw [hX, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, hAP]
  have hPR : P * R = R * P := by
    calc P * R = R * X * P * R := by rw [hRX, Matrix.one_mul]
      _ = R * P * X * R := by rw [Matrix.mul_assoc R X P, ← hPX, ← Matrix.mul_assoc]
      _ = R * P := by rw [Matrix.mul_assoc (R * P), hXR, Matrix.mul_one]
  have hPnn : 0 ≤ specNorm P := norm_nonneg _
  have hspec1P : specNorm (1 - P) ≤ specNorm P := by
    by_cases h1 : P = 1
    · rw [h1, sub_self]
      have : specNorm (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
        unfold specNorm; simp
      rw [this]
      exact norm_nonneg _
    · rw [QObliqueEig.lemma_8 P hPP hP0 h1]
  unfold specNorm
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  show ‖Matrix.toEuclideanLin R v‖ ≤ _
  set x₁ := Matrix.toEuclideanLin R (Matrix.toEuclideanLin P v) with hx₁
  set x₂ := Matrix.toEuclideanLin R (Matrix.toEuclideanLin (1 - P) v) with hx₂
  have hsplit : Matrix.toEuclideanLin R v = x₁ + x₂ := by
    rw [hx₁, hx₂, ← map_add, act_sub, act_one]
    congr 1
    abel
  have hm1 : x₁ ∈ inSub P := by
    rw [mem_in_iff P hPP, hx₁, ← act_mul, ← act_mul, ← act_mul]
    congr 1
    rw [hPR, Matrix.mul_assoc, hPP]
  have hm2 : x₂ ∈ outSub P := by
    rw [mem_out_iff P hPP, hx₂, ← act_mul, ← act_mul, hPR, Matrix.mul_assoc,
      Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, Matrix.mul_zero, map_zero,
      LinearMap.zero_apply]
  have hX1 : Matrix.toEuclideanLin X x₁ = Matrix.toEuclideanLin P v := by
    rw [hx₁, ← act_mul, hXR, act_one]
  have hX2 : Matrix.toEuclideanLin X x₂ = Matrix.toEuclideanLin (1 - P) v := by
    rw [hx₂, ← act_mul, hXR, act_one]
  have b1 : ‖x₁‖ ≤ α * (specNorm P * ‖v‖) := by
    calc ‖x₁‖ ≤ α * ‖Matrix.toEuclideanLin X x₁‖ := hin x₁ hm1
      _ = α * ‖Matrix.toEuclideanLin P v‖ := by rw [hX1]
      _ ≤ α * (specNorm P * ‖v‖) := mul_le_mul_of_nonneg_left (act_le P v) hα
  have b2 : ‖x₂‖ ≤ β * (specNorm P * ‖v‖) := by
    calc ‖x₂‖ ≤ β * ‖Matrix.toEuclideanLin X x₂‖ := hout x₂ hm2
      _ = β * ‖Matrix.toEuclideanLin (1 - P) v‖ := by rw [hX2]
      _ ≤ β * (specNorm (1 - P) * ‖v‖) := mul_le_mul_of_nonneg_left (act_le (1 - P) v) hβ
      _ ≤ β * (specNorm P * ‖v‖) := by
          gcongr
  rw [hsplit]
  calc ‖x₁ + x₂‖ ≤ ‖x₁‖ + ‖x₂‖ := norm_add_le _ _
    _ ≤ α * (specNorm P * ‖v‖) + β * (specNorm P * ‖v‖) := add_le_add b1 b2
    _ = (α + β) * specNorm P * ‖v‖ := by ring

end Bound


section NumRange

lemma act_X (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (x : EuclideanSpace ℂ (Fin N)) :
    Matrix.toEuclideanLin (1 - z • A) x = x - z • Matrix.toEuclideanLin A x := by
  rw [act_sub, act_one, map_smul, LinearMap.smul_apply]

/-- A numerical-range bound gives a lower bound for `z' - M`. -/
lemma numBound (M : Matrix (Fin N) (Fin N) ℂ) (x : EuclideanSpace ℂ (Fin N)) (δ : ℝ)
    (z' : ℂ) (hz' : ‖z'‖ = 1)
    (hM : ‖inner ℂ x (Matrix.toEuclideanLin M x)‖ ≤ (1 - δ) * ‖x‖ ^ 2) :
    δ * ‖x‖ ≤ ‖z' • x - Matrix.toEuclideanLin M x‖ := by
  by_cases hx : x = 0
  · rw [hx, norm_zero, mul_zero]; exact norm_nonneg _
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : ‖inner ℂ x (z' • x - Matrix.toEuclideanLin M x)‖ ≤
      ‖x‖ * ‖z' • x - Matrix.toEuclideanLin M x‖ := norm_inner_le_norm _ _
  have h2 : inner ℂ x (z' • x - Matrix.toEuclideanLin M x) =
      z' * ((‖x‖ : ℂ) ^ 2) - inner ℂ x (Matrix.toEuclideanLin M x) := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    rfl
  have h3 : ‖x‖ ^ 2 - (1 - δ) * ‖x‖ ^ 2 ≤ ‖inner ℂ x (z' • x - Matrix.toEuclideanLin M x)‖ := by
    rw [h2]
    have := norm_sub_norm_le (z' * ((‖x‖ : ℂ) ^ 2)) (inner ℂ x (Matrix.toEuclideanLin M x))
    have hn : ‖z' * ((‖x‖ : ℂ) ^ 2)‖ = ‖x‖ ^ 2 := by
      rw [norm_mul, hz', one_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [hn] at this
    linarith
  have : δ * ‖x‖ * ‖x‖ ≤ ‖z' • x - Matrix.toEuclideanLin M x‖ * ‖x‖ := by nlinarith
  exact le_of_mul_le_mul_right this hxpos

/-- From the numerical range of a restriction to a pointwise bound. -/
lemma numRange_pt (W : Submodule ℂ (EuclideanSpace ℂ (Fin N))) (T : Module.End ℂ W)
    (M : Matrix (Fin N) (Fin N) ℂ) (hT : ∀ y : W, ((T y : W) : EuclideanSpace ℂ (Fin N)) =
      Matrix.toEuclideanLin M y) (δ : ℝ) (hnr : numRange (V := W) T ⊆ Metric.closedBall 0 (1 - δ)) :
    ∀ x ∈ W, ‖inner ℂ x (Matrix.toEuclideanLin M x)‖ ≤ (1 - δ) * ‖x‖ ^ 2 := by
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, inner_zero_left, norm_zero, norm_zero]; simp
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set c : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ) with hc
  set xh : W := c • ⟨x, hx⟩ with hxh
  have hxh1 : ‖xh‖ = 1 := by
    rw [hxh, norm_smul, hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    show ‖x‖⁻¹ * ‖x‖ = 1
    exact inv_mul_cancel₀ hxpos.ne'
  have hmem : inner ℂ xh (T xh) ∈ numRange (V := W) T := ⟨xh, hxh1, rfl⟩
  have hb := hnr hmem
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  have hval : inner ℂ xh (T xh) = ((‖x‖⁻¹ ^ 2 : ℝ) : ℂ) * inner ℂ x (Matrix.toEuclideanLin M x) := by
    rw [Submodule.coe_inner, hT, hxh]
    simp only [Submodule.coe_smul, map_smul, inner_smul_left, inner_smul_right, hc,
      Complex.conj_ofReal]
    push_cast
    ring
  rw [hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hb
  have hx2 : 0 < ‖x‖ ^ 2 := by positivity
  have : ‖inner ℂ x (Matrix.toEuclideanLin M x)‖ ≤ (1 - δ) * ‖x‖ ^ 2 := by
    have e : ‖x‖⁻¹ ^ 2 * ‖inner ℂ x (Matrix.toEuclideanLin M x)‖ * ‖x‖ ^ 2 =
        ‖inner ℂ x (Matrix.toEuclideanLin M x)‖ := by
      field_simp
    nlinarith
  exact this

end NumRange


section Part2

lemma part2 (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (hP : rieszCircle A ≠ 0)
    (δn : ℝ) (hδ0 : 0 < δn) (hδ1 : δn < 1) (hnr : NumRangeGap A (rieszCircle A) δn) (θ : ℝ) :
    specNorm ((1 - Complex.exp (-((θ : ℂ) * Complex.I)) • A)⁻¹) ≤
      2 * (1 + Real.sqrt 2) * specNorm (rieszCircle A) / δn := by
  obtain ⟨hPP, hAP, B, hBA, hAB, hBP, hPB⟩ := proj_facts A hA
  set P := rieszCircle A with hPdef
  set z := Complex.exp (-((θ : ℂ) * Complex.I)) with hz
  have hz1 : ‖z‖ = 1 := by
    rw [hz, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hin := numRange_pt (inSub P) (inRestr A P) A (inRestr_apply A P hPP hAP) δn hnr.1
  have hout := numRange_pt (outSub P) (outRestrInv A P) B
    (outRestrInv_apply A P B hPP hAP hBA hAB hPB) δn hnr.2
  have bin : ∀ x ∈ inSub P, ‖x‖ ≤ (1 / δn) * ‖Matrix.toEuclideanLin (1 - z • A) x‖ := by
    intro x hx
    have h := numBound (z • A) x δn 1 (by simp) (by
      rw [map_smul, LinearMap.smul_apply, inner_smul_right, norm_mul, hz1, one_mul]
      exact hin x hx)
    rw [one_smul, map_smul, LinearMap.smul_apply] at h
    rw [act_X, div_mul_eq_mul_div, one_mul, le_div_iff₀ hδ0]
    linarith
  have bout : ∀ x ∈ outSub P, ‖x‖ ≤ (1 + 1 / δn) * ‖Matrix.toEuclideanLin (1 - z • A) x‖ := by
    intro x hx
    set w := Matrix.toEuclideanLin A x with hw
    have hwmem : w ∈ outSub P := inv_out A P hPP hAP x hx
    have hBw : Matrix.toEuclideanLin B w = x := by
      rw [hw, ← act_mul, hBA, act_sub, act_one, (mem_out_iff P hPP x).mp hx, sub_zero]
    have h := numBound B w δn z hz1 (hout w hwmem)
    rw [hBw] at h
    rw [act_X]
    set u := x - z • w with hu
    have hnu : ‖z • w - x‖ = ‖u‖ := by rw [hu, ← norm_neg, neg_sub]
    rw [hnu] at h
    have hxu : x = u + z • w := by rw [hu]; abel
    have hw' : ‖w‖ ≤ ‖u‖ / δn := by rw [le_div_iff₀ hδ0]; linarith
    calc ‖x‖ = ‖u + z • w‖ := by rw [← hxu]
      _ ≤ ‖u‖ + ‖z • w‖ := norm_add_le _ _
      _ = ‖u‖ + ‖w‖ := by rw [norm_smul, hz1, one_mul]
      _ ≤ ‖u‖ + ‖u‖ / δn := by linarith
      _ = (1 + 1 / δn) * ‖u‖ := by ring
  have hb := resolvent_bound A hA hP θ (1 / δn) (1 + 1 / δn) (by positivity) (by positivity)
    bin bout
  have hPn : 0 ≤ specNorm P := norm_nonneg _
  have hs : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc specNorm ((1 - z • A)⁻¹) ≤ (1 / δn + (1 + 1 / δn)) * specNorm P := hb
    _ ≤ 2 * (1 + Real.sqrt 2) * specNorm P / δn := by
        rw [le_div_iff₀ hδ0]
        have e : (1 / δn + (1 + 1 / δn)) * specNorm P * δn = (2 + δn) * specNorm P := by
          field_simp
          ring
        rw [e]
        have : 2 + δn ≤ 2 * (1 + Real.sqrt 2) := by linarith
        nlinarith

end Part2


section Part3

lemma eig_mem_spectrum (A : Matrix (Fin N) (Fin N) ℂ) (μ : ℂ) (v : EuclideanSpace ℂ (Fin N))
    (hv : v ≠ 0) (h : Matrix.toEuclideanLin A v = μ • v) : μ ∈ spectrum ℂ A := by
  rw [spectrum.mem_iff]
  intro hu
  obtain ⟨U, hU⟩ := hu
  have h0 : Matrix.toEuclideanLin (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) μ - A) v = 0 := by
    rw [act_sub, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, act_one, h,
      sub_self]
  have h1 : Matrix.toEuclideanLin ((U⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)
      (Matrix.toEuclideanLin (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) μ - A) v) = v := by
    rw [← act_mul, ← hU, Units.inv_mul, act_one]
  rw [h0, map_zero] at h1
  exact hv h1.symm

lemma linNorm_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (f : V →ₗ[ℂ] W) (y : V) :
    ‖f y‖ ≤ linNorm f * ‖y‖ :=
  (LinearMap.toContinuousLinearMap f).le_opNorm y

lemma diag_bound (A : Matrix (Fin N) (Fin N) ℂ) (W : Submodule ℂ (EuclideanSpace ℂ (Fin N)))
    (T : Module.End ℂ W)
    (hT : ∀ y : W, ((T y : W) : EuclideanSpace ℂ (Fin N)) = Matrix.toEuclideanLin A y)
    (κ δ : ℝ) (hδ : 0 < δ) (hdiag : IsDiagWithCond (V := W) T κ) (hgap : EigGapLB A δ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ∀ x ∈ W, ‖x‖ ≤ (κ / δ) * ‖x - z • Matrix.toEuclideanLin A x‖ := by
  obtain ⟨e, d, he, hκ⟩ := hdiag
  intro x hx
  set D : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) :=
    Matrix.toEuclideanLin (Matrix.diagonal d) with hD
  have hDapp : ∀ a : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)), ∀ i, (D a) i = d i * a i := by
    intro a i
    simp [hD, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  -- `T ∘ e = e ∘ D`
  have hTe : T ∘ₗ (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →ₗ[ℂ] W) =
      (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →ₗ[ℂ] W) ∘ₗ D := by
    apply (EuclideanSpace.basisFun (Fin (Module.finrank ℂ W)) ℂ).toBasis.ext
    intro i
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearEquiv.coe_coe]
    rw [he i]
    have : D (EuclideanSpace.single i 1) = d i • EuclideanSpace.single i 1 := by
      ext j
      rw [hDapp]
      by_cases hij : j = i
      · subst hij; simp
      · simp [EuclideanSpace.single_apply, hij]
    rw [this, map_smul]
  -- eigenvalue gap
  have hgapi : ∀ i, δ ≤ ‖1 - z * d i‖ := by
    intro i
    set s : W := e (EuclideanSpace.single i 1) with hs
    have hs0 : (s : EuclideanSpace ℂ (Fin N)) ≠ 0 := by
      intro h0
      have : s = 0 := Subtype.ext h0
      rw [hs] at this
      have h1 := congrArg e.symm this
      rw [LinearEquiv.symm_apply_apply, map_zero] at h1
      have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) => v i) h1
      simp at h2
    have heig : Matrix.toEuclideanLin A s = d i • (s : EuclideanSpace ℂ (Fin N)) := by
      rw [← hT, hs, he i]
      rfl
    have hmem := eig_mem_spectrum A (d i) s hs0 heig
    have h1 := hgap _ hmem
    have h2 : |‖d i‖ - 1| ≤ ‖1 - z * d i‖ := by
      have := abs_norm_sub_norm_le (1 : ℂ) (z * d i)
      rw [norm_one, norm_mul, hz, one_mul, abs_sub_comm] at this
      exact this
    linarith
  set xt : W := ⟨x, hx⟩ with hxt
  set a := e.symm xt with ha
  set b := a - z • D a with hb
  have hxe : xt = e a := by rw [ha, LinearEquiv.apply_symm_apply]
  have hTx : T xt = e (D a) := by
    rw [hxe]
    exact LinearMap.congr_fun hTe a
  have heb : e b = xt - z • T xt := by
    rw [hb, map_sub, map_smul, hTx, ← hxe]
  have hcoe : ((xt - z • T xt : W) : EuclideanSpace ℂ (Fin N)) = x - z • Matrix.toEuclideanLin A x := by
    rw [Submodule.coe_sub, Submodule.coe_smul, hT]
  -- `δ ‖a‖ ≤ ‖b‖`
  have hab : δ * ‖a‖ ≤ ‖b‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    have hcomp : ∀ i, (δ * ‖a i‖) ^ 2 ≤ ‖b i‖ ^ 2 := by
      intro i
      have hbi : b i = (1 - z * d i) * a i := by
        rw [hb]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hDapp]
        ring
      rw [hbi, norm_mul]
      have := hgapi i
      have h0 : 0 ≤ ‖a i‖ := norm_nonneg _
      have hδ0 : 0 ≤ δ := hδ.le
      have h1 : δ * ‖a i‖ ≤ ‖1 - z * d i‖ * ‖a i‖ := mul_le_mul_of_nonneg_right this h0
      exact pow_le_pow_left₀ (by positivity) h1 2
    have hsum : δ ^ 2 * ∑ i, ‖a i‖ ^ 2 ≤ ∑ i, ‖b i‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => by have := hcomp i; nlinarith)
    have hsq : δ * Real.sqrt (∑ i, ‖a i‖ ^ 2) = Real.sqrt (δ ^ 2 * ∑ i, ‖a i‖ ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ.le]
    rw [hsq]
    exact Real.sqrt_le_sqrt hsum
  have hn1 : ‖x‖ = ‖e a‖ := by
    rw [← hxe]
    rfl
  have hn2 : ‖b‖ ≤ linNorm (e.symm : W →ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) *
      ‖x - z • Matrix.toEuclideanLin A x‖ := by
    have := linNorm_le (e.symm : W →ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) (e b)
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at this
    rw [heb] at this
    calc ‖b‖ ≤ _ := this
      _ = _ := by
        congr 1
        rw [← hcoe]
        rfl
  have hn3 : ‖e a‖ ≤ linNorm (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →ₗ[ℂ] W) * ‖a‖ :=
    linNorm_le (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →ₗ[ℂ] W) a
  have hL1 : 0 ≤ linNorm (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →ₗ[ℂ] W) := by
    unfold linNorm; exact ContinuousLinearMap.opNorm_nonneg _
  have hL2 : 0 ≤ linNorm (e.symm : W →ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) := by
    unfold linNorm; exact ContinuousLinearMap.opNorm_nonneg _
  rw [hn1]
  calc ‖e a‖ ≤ linNorm (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →ₗ[ℂ] W) * ‖a‖ := hn3
    _ ≤ linNorm (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →ₗ[ℂ] W) * (‖b‖ / δ) := by
        apply mul_le_mul_of_nonneg_left _ hL1
        rw [le_div_iff₀ hδ]; linarith
    _ ≤ linNorm (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →ₗ[ℂ] W) *
        (linNorm (e.symm : W →ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) *
          ‖x - z • Matrix.toEuclideanLin A x‖ / δ) := by
        apply mul_le_mul_of_nonneg_left _ hL1
        exact div_le_div_of_nonneg_right hn2 hδ.le
    _ = (linNorm (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →ₗ[ℂ] W) *
          linNorm (e.symm : W →ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W)))) / δ *
          ‖x - z • Matrix.toEuclideanLin A x‖ := by ring
    _ ≤ κ / δ * ‖x - z • Matrix.toEuclideanLin A x‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact div_le_div_of_nonneg_right hκ hδ.le

lemma part3 (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (hP : rieszCircle A ≠ 0)
    (κ δe : ℝ) (hδ : 0 < δe) (hdiag : BlocksDiag A (rieszCircle A) κ) (hgap : EigGapLB A δe)
    (θ : ℝ) :
    specNorm ((1 - Complex.exp (-((θ : ℂ) * Complex.I)) • A)⁻¹) ≤
      2 * κ * specNorm (rieszCircle A) / δe := by
  obtain ⟨hPP, hAP, -⟩ := proj_facts A hA
  set P := rieszCircle A with hPdef
  set z := Complex.exp (-((θ : ℂ) * Complex.I)) with hz
  have hz1 : ‖z‖ = 1 := by
    rw [hz, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hκ0 : 0 ≤ κ := by
    obtain ⟨e, d, -, hκ⟩ := hdiag.1
    refine le_trans (mul_nonneg ?_ ?_) hκ <;>
      (unfold linNorm; exact ContinuousLinearMap.opNorm_nonneg _)
  have bin := diag_bound A (inSub P) (inRestr A P) (inRestr_apply A P hPP hAP) κ δe hδ hdiag.1
    hgap z hz1
  have bout := diag_bound A (outSub P) (outRestr A P) (outRestr_apply A P hPP hAP) κ δe hδ
    hdiag.2 hgap z hz1
  have hb := resolvent_bound A hA hP θ (κ / δe) (κ / δe) (by positivity) (by positivity)
    (fun x hx => by rw [act_X]; exact bin x hx) (fun x hx => by rw [act_X]; exact bout x hx)
  calc specNorm ((1 - z • A)⁻¹) ≤ (κ / δe + κ / δe) * specNorm P := hb
    _ = 2 * κ * specNorm P / δe := by ring

end Part3


section Part1

variable {W : Submodule ℂ (EuclideanSpace ℂ (Fin N))}

lemma endNorm_le_apply (S : Module.End ℂ W) (y : W) : ‖S y‖ ≤ endNorm S * ‖y‖ :=
  (LinearMap.toContinuousLinearMap S).le_opNorm y

lemma aeval_CX (T : Module.End ℂ W) (z : ℂ) :
    Polynomial.aeval T (Polynomial.C z * Polynomial.X) = z • T := by
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_one_mul]

/-- The spectral-set bound applied to a polynomial. -/
lemma ss_poly (T : Module.End ℂ W) (K : Set ℂ) (c : ℝ) (hss : IsSpectralSet (V := W) K c T)
    (hc : 0 ≤ c) (p : Polynomial ℂ) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ w ∈ K, ‖p.eval w‖ ≤ M) :
    endNorm (Polynomial.aeval T p) ≤ c * M := by
  have h := hss.2.2 (fun w => p.eval w) Set.univ isOpen_univ (Set.subset_univ K)
    (Polynomial.differentiable p).differentiableOn
  erw [endFun_poly (V := W) T p] at h
  refine le_trans h (mul_le_mul_of_nonneg_left ?_ hc)
  unfold supNormOn
  apply Real.sSup_le _ hM0
  rintro y ⟨w, hw, rfl⟩
  exact hM w hw

lemma geom_bound (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (z w : ℂ) (hz : ‖z‖ = 1)
    (hw : ‖w‖ ≤ 1 - δ) (J : ℕ) (s : ℕ) (hs : s ≤ 1) :
    ‖∑ j ∈ Finset.range J, (z * w) ^ (j + s)‖ ≤ 1 / δ := by
  have hzw : ‖z * w‖ ≤ 1 - δ := by rw [norm_mul, hz, one_mul]; exact hw
  calc ‖∑ j ∈ Finset.range J, (z * w) ^ (j + s)‖
      ≤ ∑ j ∈ Finset.range J, ‖z * w‖ ^ (j + s) := by
        refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [norm_pow]
    _ ≤ ∑ j ∈ Finset.range J, (1 - δ) ^ j := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        calc ‖z * w‖ ^ (j + s) ≤ (1 - δ) ^ (j + s) :=
              pow_le_pow_left₀ (norm_nonneg _) hzw _
          _ ≤ (1 - δ) ^ j := pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
    _ ≤ 1 / δ := by
        have := geom_sum_Ico_le_of_lt_one (m := 0) (n := J) (x := 1 - δ) (by linarith) (by linarith)
        rw [Finset.range_eq_Ico]
        calc ∑ i ∈ Finset.Ico 0 J, (1 - δ) ^ i ≤ (1 - δ) ^ 0 / (1 - (1 - δ)) := this
          _ = 1 / δ := by simp

/-- Lower bound for `1 - zT` from a spectral set in the disc of radius `1 - δ`. -/
lemma ss_lower (T : Module.End ℂ W) (K : Set ℂ) (c δ : ℝ) (hss : IsSpectralSet (V := W) K c T)
    (hc : 0 ≤ c) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : K ⊆ Metric.closedBall 0 (1 - δ)) (z : ℂ)
    (hz : ‖z‖ = 1) (x : W) : ‖x‖ ≤ c / δ * ‖x - z • T x‖ := by
  have hKn : ∀ w ∈ K, ‖w‖ ≤ 1 - δ := fun w hw => by
    have := hK hw; rwa [Metric.mem_closedBall, dist_zero_right] at this
  have key : ∀ J : ℕ, ‖x‖ ≤ c / δ * ‖x - z • T x‖ + c * (1 - δ) ^ J * ‖x‖ := by
    intro J
    set S : Module.End ℂ W := ∑ j ∈ Finset.range J, (z • T) ^ j with hS
    have htel : S * (1 - z • T) = 1 - (z • T) ^ J := by
      rw [hS]
      exact geom_sum_mul_neg (z • T) J
    have hx : x = S (x - z • T x) + ((z • T) ^ J) x := by
      have : S (x - z • T x) = (S * (1 - z • T)) x := by
        simp [Module.End.mul_apply, map_sub, map_smul]
      rw [this, htel]
      simp
    have hSp : S = Polynomial.aeval T (∑ j ∈ Finset.range J, (Polynomial.C z * Polynomial.X) ^ j) := by
      rw [hS, map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_pow, aeval_CX]
    have hSn : endNorm S ≤ c * (1 / δ) := by
      rw [hSp]
      refine ss_poly T K c hss hc _ _ (by positivity) (fun w hw => ?_)
      rw [Polynomial.eval_finset_sum]
      simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have := geom_bound δ hδ0 hδ1 z w hz (hKn w hw) J 0 (by norm_num)
      simpa using this
    have hPn : endNorm ((z • T) ^ J) ≤ c * (1 - δ) ^ J := by
      have e : (z • T) ^ J = Polynomial.aeval T ((Polynomial.C z * Polynomial.X) ^ J) := by
        rw [map_pow, aeval_CX]
      rw [e]
      have h1d : 0 ≤ 1 - δ := by linarith
      refine ss_poly T K c hss hc _ _ (pow_nonneg h1d J) (fun w hw => ?_)
      simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        norm_pow, norm_mul, hz, one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (hKn w hw) J
    calc ‖x‖ = ‖S (x - z • T x) + ((z • T) ^ J) x‖ := by rw [← hx]
      _ ≤ ‖S (x - z • T x)‖ + ‖((z • T) ^ J) x‖ := norm_add_le _ _
      _ ≤ endNorm S * ‖x - z • T x‖ + endNorm ((z • T) ^ J) * ‖x‖ :=
          add_le_add (endNorm_le_apply _ _) (endNorm_le_apply _ _)
      _ ≤ c * (1 / δ) * ‖x - z • T x‖ + c * (1 - δ) ^ J * ‖x‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hSn (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hPn (norm_nonneg _))
      _ = c / δ * ‖x - z • T x‖ + c * (1 - δ) ^ J * ‖x‖ := by ring
  have hlim : Filter.Tendsto (fun J : ℕ => c / δ * ‖x - z • T x‖ + c * (1 - δ) ^ J * ‖x‖)
      Filter.atTop (nhds (c / δ * ‖x - z • T x‖)) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - δ) (by linarith) (by linarith)
    have h2 := ((h1.const_mul c).mul_const ‖x‖)
    have h3 := (tendsto_const_nhds (x := c / δ * ‖x - z • T x‖)).add h2
    simpa using h3
  exact ge_of_tendsto' hlim key

end Part1


section Part1b

variable {W : Submodule ℂ (EuclideanSpace ℂ (Fin N))}

/-- Out-part: `T = S⁻¹` has the spectral set; bound `1 - zS`. -/
lemma ss_lower_out (T S : Module.End ℂ W) (hTS : T * S = 1) (K : Set ℂ) (c δ : ℝ)
    (hss : IsSpectralSet (V := W) K c T) (hc : 0 ≤ c) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hK : K ⊆ Metric.closedBall 0 (1 - δ)) (z : ℂ) (hz : ‖z‖ = 1) (x : W) :
    ‖x‖ ≤ c / δ * ‖x - z • S x‖ := by
  have hKn : ∀ w ∈ K, ‖w‖ ≤ 1 - δ := fun w hw => by
    have := hK hw; rwa [Metric.mem_closedBall, dist_zero_right] at this
  set zb := (starRingEnd ℂ) z with hzb
  have hzb1 : ‖zb‖ = 1 := by rw [hzb, Complex.norm_conj, hz]
  have hzz : zb * z = 1 := by
    rw [hzb, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  set u := x - z • S x with hu
  have hrel : x - zb • T x = -(zb • T u) := by
    have hTSx : T (S x) = x := by
      rw [← Module.End.mul_apply, hTS, Module.End.one_apply]
    rw [hu, map_sub, map_smul, hTSx, smul_sub, smul_smul, hzz, one_smul]
    abel
  have key : ∀ J : ℕ, ‖x‖ ≤ c / δ * ‖u‖ + c * (1 - δ) ^ J * ‖x‖ := by
    intro J
    set S' : Module.End ℂ W := ∑ j ∈ Finset.range J, (zb • T) ^ j with hS'
    set Q : Module.End ℂ W := ∑ j ∈ Finset.range J, (zb • T) ^ (j + 1) with hQ
    have htel : S' * (1 - zb • T) = 1 - (zb • T) ^ J := by
      rw [hS']
      exact geom_sum_mul_neg (zb • T) J
    have hQ' : Q = S' * (zb • T) := by
      rw [hQ, hS', Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [pow_succ]
    have hx : x = -(Q u) + ((zb • T) ^ J) x := by
      have h1 : S' (x - zb • T x) = x - ((zb • T) ^ J) x := by
        have : S' (x - zb • T x) = (S' * (1 - zb • T)) x := by
          simp [Module.End.mul_apply, map_sub, map_smul]
        rw [this, htel]
        simp
      have h2 : S' (x - zb • T x) = -(Q u) := by
        rw [hrel, map_neg, hQ', Module.End.mul_apply]
        rfl
      rw [h2] at h1
      rw [h1]
      abel
    have hQp : Q = Polynomial.aeval T
        (∑ j ∈ Finset.range J, (Polynomial.C zb * Polynomial.X) ^ (j + 1)) := by
      rw [hQ, map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_pow, aeval_CX]
    have hQn : endNorm Q ≤ c * (1 / δ) := by
      rw [hQp]
      refine ss_poly T K c hss hc _ _ (by positivity) (fun w hw => ?_)
      rw [Polynomial.eval_finset_sum]
      simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact geom_bound δ hδ0 hδ1 zb w hzb1 (hKn w hw) J 1 le_rfl
    have hPn : endNorm ((zb • T) ^ J) ≤ c * (1 - δ) ^ J := by
      have e : (zb • T) ^ J = Polynomial.aeval T ((Polynomial.C zb * Polynomial.X) ^ J) := by
        rw [map_pow, aeval_CX]
      rw [e]
      have h1d : 0 ≤ 1 - δ := by linarith
      refine ss_poly T K c hss hc _ _ (pow_nonneg h1d J) (fun w hw => ?_)
      simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        norm_pow, norm_mul, hzb1, one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (hKn w hw) J
    calc ‖x‖ = ‖-(Q u) + ((zb • T) ^ J) x‖ := by rw [← hx]
      _ ≤ ‖-(Q u)‖ + ‖((zb • T) ^ J) x‖ := norm_add_le _ _
      _ = ‖Q u‖ + ‖((zb • T) ^ J) x‖ := by rw [norm_neg]
      _ ≤ endNorm Q * ‖u‖ + endNorm ((zb • T) ^ J) * ‖x‖ :=
          add_le_add (endNorm_le_apply _ _) (endNorm_le_apply _ _)
      _ ≤ c * (1 / δ) * ‖u‖ + c * (1 - δ) ^ J * ‖x‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hQn (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hPn (norm_nonneg _))
      _ = c / δ * ‖u‖ + c * (1 - δ) ^ J * ‖x‖ := by ring
  have hlim : Filter.Tendsto (fun J : ℕ => c / δ * ‖u‖ + c * (1 - δ) ^ J * ‖x‖)
      Filter.atTop (nhds (c / δ * ‖u‖)) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - δ) (by linarith) (by linarith)
    have h2 := ((h1.const_mul c).mul_const ‖x‖)
    have h3 := (tendsto_const_nhds (x := c / δ * ‖u‖)).add h2
    simpa using h3
  exact ge_of_tendsto' hlim key

end Part1b

lemma part1 (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (hP : rieszCircle A ≠ 0)
    (c δ : ℝ) (hc : 1 ≤ c) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hss : HasSpectralSetsGap A (rieszCircle A) c δ) (θ : ℝ) :
    specNorm ((1 - Complex.exp (-((θ : ℂ) * Complex.I)) • A)⁻¹) ≤
      2 * c * specNorm (rieszCircle A) / δ := by
  obtain ⟨hPP, hAP, B, hBA, hAB, hBP, hPB⟩ := proj_facts A hA
  set P := rieszCircle A with hPdef
  set z := Complex.exp (-((θ : ℂ) * Complex.I)) with hz
  have hz1 : ‖z‖ = 1 := by
    rw [hz, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  obtain ⟨Kin, Kout, hin, hout, hKin, hKout⟩ := hss
  have hc0 : 0 ≤ c := by linarith
  have bin : ∀ x ∈ inSub P, ‖x‖ ≤ c / δ * ‖Matrix.toEuclideanLin (1 - z • A) x‖ := by
    intro x hx
    have h := ss_lower (inRestr A P) Kin c δ hin hc0 hδ0 hδ1 hKin z hz1 ⟨x, hx⟩
    rw [act_X]
    have e : ((⟨x, hx⟩ : inSub P) - z • inRestr A P ⟨x, hx⟩ : inSub P) =
        (⟨x - z • Matrix.toEuclideanLin A x, by
          exact (inSub P).sub_mem hx ((inSub P).smul_mem z (inv_in A P hPP hAP x hx))⟩ : inSub P) := by
      apply Subtype.ext
      rw [Submodule.coe_sub, Submodule.coe_smul, inRestr_apply A P hPP hAP]
    rw [e] at h
    exact h
  have hTS : outRestrInv A P * outRestr A P = 1 := by
    refine LinearMap.ext (fun y => Subtype.ext ?_)
    show ((outRestrInv A P (outRestr A P y) : outSub P) : EuclideanSpace ℂ (Fin N)) =
      (y : EuclideanSpace ℂ (Fin N))
    rw [outRestrInv_apply A P B hPP hAP hBA hAB hPB, outRestr_apply A P hPP hAP, ← act_mul, hBA,
      act_sub, act_one, (mem_out_iff P hPP _).mp y.2, sub_zero]
  have bout : ∀ x ∈ outSub P, ‖x‖ ≤ c / δ * ‖Matrix.toEuclideanLin (1 - z • A) x‖ := by
    intro x hx
    have h := ss_lower_out (outRestrInv A P) (outRestr A P) hTS Kout c δ hout hc0 hδ0 hδ1 hKout
      z hz1 ⟨x, hx⟩
    rw [act_X]
    have e : ((⟨x, hx⟩ : outSub P) - z • outRestr A P ⟨x, hx⟩ : outSub P) =
        (⟨x - z • Matrix.toEuclideanLin A x, by
          exact (outSub P).sub_mem hx ((outSub P).smul_mem z (inv_out A P hPP hAP x hx))⟩ :
            outSub P) := by
      apply Subtype.ext
      rw [Submodule.coe_sub, Submodule.coe_smul, outRestr_apply A P hPP hAP]
    rw [e] at h
    exact h
  have hb := resolvent_bound A hA hP θ (c / δ) (c / δ) (by positivity) (by positivity) bin bout
  calc specNorm ((1 - z • A)⁻¹) ≤ (c / δ + c / δ) * specNorm P := hb
    _ = 2 * c * specNorm P / δ := by ring

end P7Aux

namespace C12Aux

open Polynomial

variable {N : ℕ}

lemma range_image_roots (ω : ℂ) (n : ℕ) (hn : 0 < n) (hω : IsPrimitiveRoot ω n) :
    (Finset.range n).image (fun k => ω ^ k) = Polynomial.nthRootsFinset n (1 : ℂ) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨k, -, rfl⟩ := hx
    rw [Polynomial.mem_nthRootsFinset hn, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  · rw [hω.card_nthRootsFinset, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact hω.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab

lemma prod_X_sub (ω : ℂ) (n : ℕ) (hn : 0 < n) (hω : IsPrimitiveRoot ω n) :
    ∏ k ∈ Finset.range n, (X - C (ω ^ k)) = X ^ n - 1 := by
  rw [X_pow_sub_one_eq_prod hn hω, ← range_image_roots ω n hn hω, Finset.prod_image]
  intro a ha b hb hab
  exact hω.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab

/-- `∏_k (1 - ω^k X) = 1 - X^n`. -/
lemma prod_one_sub (ω : ℂ) (n : ℕ) (hn : 0 < n) (hω : IsPrimitiveRoot ω n) :
    ∏ k ∈ Finset.range n, (1 - C (ω ^ k) * X) = 1 - X ^ n := by
  apply Polynomial.funext
  intro w
  rw [eval_prod, eval_sub, eval_one, eval_pow, eval_X]
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  by_cases hw : w = 0
  · subst hw
    simp [zero_pow hn.ne']
  · have h1 := congrArg (Polynomial.eval w⁻¹) (prod_X_sub ω n hn hω)
    rw [eval_prod, eval_sub, eval_one, eval_pow, eval_X] at h1
    simp only [eval_sub, eval_X, eval_C] at h1
    have h2 : ∏ k ∈ Finset.range n, (1 - ω ^ k * w) =
        w ^ n * ∏ k ∈ Finset.range n, (w⁻¹ - ω ^ k) := by
      rw [← Finset.card_range n, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      field_simp
    rw [h2, h1, mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hw, one_pow]

/-- `Σ_k ∏_{j ≠ k} (1 - ω^j X) = n`. -/
lemma sum_prod_erase (ω : ℂ) (n : ℕ) (hn : 0 < n) (hω : IsPrimitiveRoot ω n) :
    ∑ k ∈ Finset.range n, ∏ j ∈ (Finset.range n).erase k, (1 - C (ω ^ j) * X) = C (n : ℂ) := by
  have hP := prod_one_sub ω n hn hω
  -- derivative identity
  have hD : ∑ k ∈ Finset.range n, (∏ j ∈ (Finset.range n).erase k, (1 - C (ω ^ j) * X)) *
      C (ω ^ k) = C (n : ℂ) * X ^ (n - 1) := by
    have h := congrArg Polynomial.derivative hP
    rw [Polynomial.derivative_prod_finset] at h
    simp only [derivative_sub, derivative_one, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X, mul_one, zero_sub, derivative_X_pow, mul_neg, Finset.sum_neg_distrib,
      neg_inj] at h
    rw [h]
  have hsplit : ∀ k ∈ Finset.range n, ∏ j ∈ (Finset.range n).erase k, (1 - C (ω ^ j) * X) =
      (1 - X ^ n) + X * ((∏ j ∈ (Finset.range n).erase k, (1 - C (ω ^ j) * X)) * C (ω ^ k)) := by
    intro k hk
    have := Finset.prod_erase_mul (Finset.range n) (fun j => 1 - C (ω ^ j) * X) hk
    rw [hP] at this
    rw [← this]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    ← Finset.mul_sum, hD, nsmul_eq_mul]
  have hX : (X : ℂ[X]) * (C (n : ℂ) * X ^ (n - 1)) = C (n : ℂ) * X ^ n := by
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hn]
  rw [hX]
  simp only [map_natCast]
  ring

/-- Pearcy's argument: the power inequality for the numerical radius. -/
lemma pearcy {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (S : Module.End ℂ V)
    (hS : ∀ x : V, ‖inner ℂ x (S x)‖ ≤ ‖x‖ ^ 2) (n : ℕ) (hn : 0 < n) (x : V) :
    ‖inner ℂ x ((S ^ n) x)‖ ≤ ‖x‖ ^ 2 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hωdef
  have hω : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hω1 : ∀ k : ℕ, ‖ω ^ k‖ = 1 := fun k => by
    rw [norm_pow, hω.norm'_eq_one hn.ne', one_pow]
  -- the key inequality: for `‖z‖ < 1`, `Re ⟪x, (1 - z^n S^n) x⟫ ≥ 0`
  have key : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (inner ℂ x (x - z ^ n • (S ^ n) x)).re := by
    intro z hz
    set U : Module.End ℂ V := z • S with hU
    set Q : ℕ → ℂ[X] := fun k => ∏ j ∈ (Finset.range n).erase k, (1 - C (ω ^ j) * X) with hQ
    set y : ℕ → V := fun k => (Polynomial.aeval U (Q k)) x with hy
    have hUn : (U ^ n) x = z ^ n • (S ^ n) x := by
      rw [hU, _root_.smul_pow, LinearMap.smul_apply]
    have hlin : ∀ (c : ℂ) (v : V), (Polynomial.aeval U (1 - C c * X)) v = v - (c * z) • S v := by
      intro c v
      rw [map_sub, map_one, map_mul, aeval_C, aeval_X, LinearMap.sub_apply, Module.End.one_apply,
        Module.End.mul_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
        Module.End.one_apply, hU, LinearMap.smul_apply, smul_smul]
    have hyk : ∀ k ∈ Finset.range n, y k - (ω ^ k * z) • S (y k) = x - z ^ n • (S ^ n) x := by
      intro k hk
      have h1 : Polynomial.aeval U ((1 - C (ω ^ k) * X) * Q k) = 1 - U ^ n := by
        rw [hQ]
        simp only
        rw [Finset.mul_prod_erase (Finset.range n) (fun j => 1 - C (ω ^ j) * X) hk,
          prod_one_sub ω n hn hω, map_sub, map_one, map_pow, aeval_X]
      have h2 : (Polynomial.aeval U ((1 - C (ω ^ k) * X) * Q k)) x = x - z ^ n • (S ^ n) x := by
        rw [h1, LinearMap.sub_apply, Module.End.one_apply, hUn]
      rw [map_mul, Module.End.mul_apply, hlin] at h2
      exact h2
    have hsum : ∑ k ∈ Finset.range n, y k = (n : ℂ) • x := by
      have h1 : Polynomial.aeval U (∑ k ∈ Finset.range n, Q k) = Polynomial.aeval U (C (n : ℂ)) := by
        rw [hQ, sum_prod_erase ω n hn hω]
      have h2 : (Polynomial.aeval U (∑ k ∈ Finset.range n, Q k)) x =
          (Polynomial.aeval U (C (n : ℂ))) x := by rw [h1]
      rw [map_sum, LinearMap.sum_apply, aeval_C, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, Module.End.one_apply] at h2
      exact h2
    have hre : ∀ k ∈ Finset.range n, 0 ≤ (inner ℂ (y k) (y k - (ω ^ k * z) • S (y k))).re := by
      intro k _
      rw [inner_sub_right, inner_smul_right, Complex.sub_re]
      have hself : (inner ℂ (y k) (y k)).re = ‖y k‖ ^ 2 := by
        have := inner_self_eq_norm_sq (𝕜 := ℂ) (y k)
        simpa using this
      rw [hself]
      have hb : ((ω ^ k * z) * inner ℂ (y k) (S (y k))).re ≤ ‖y k‖ ^ 2 := by
        calc ((ω ^ k * z) * inner ℂ (y k) (S (y k))).re
            ≤ ‖(ω ^ k * z) * inner ℂ (y k) (S (y k))‖ := Complex.re_le_norm _
          _ = ‖z‖ * ‖inner ℂ (y k) (S (y k))‖ := by rw [norm_mul, norm_mul, hω1, one_mul]
          _ ≤ 1 * ‖y k‖ ^ 2 := mul_le_mul hz.le (hS _) (norm_nonneg _) zero_le_one
          _ = ‖y k‖ ^ 2 := one_mul _
      linarith
    have htot : (n : ℂ) * inner ℂ x (x - z ^ n • (S ^ n) x) =
        ∑ k ∈ Finset.range n, inner ℂ (y k) (y k - (ω ^ k * z) • S (y k)) := by
      have h3 : inner ℂ ((n : ℂ) • x) (x - z ^ n • (S ^ n) x) =
          ∑ k ∈ Finset.range n, inner ℂ (y k) (x - z ^ n • (S ^ n) x) := by
        rw [← hsum, sum_inner]
      rw [inner_smul_left, Complex.conj_natCast] at h3
      rw [h3]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [hyk k hk]
    have hpos : 0 ≤ ((n : ℂ) * inner ℂ x (x - z ^ n • (S ^ n) x)).re := by
      rw [htot, Complex.re_sum]
      exact Finset.sum_nonneg hre
    have hre' : ((n : ℂ) * inner ℂ x (x - z ^ n • (S ^ n) x)).re =
        (n : ℝ) * (inner ℂ x (x - z ^ n • (S ^ n) x)).re := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    rw [hre'] at hpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    exact (mul_nonneg_iff_of_pos_left hnR).mp hpos
  -- conclusion
  set a := inner ℂ x ((S ^ n) x) with ha
  by_cases ha0 : a = 0
  · rw [ha0, norm_zero]; positivity
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  set u : ℂ := (starRingEnd ℂ) a / (‖a‖ : ℂ) with hu
  set v : ℂ := Complex.exp (Complex.I * (Complex.arg u / n)) with hv
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self hapos.ne']
  have hvn : v ^ n = u := by
    rw [hv, ← Complex.exp_nat_mul]
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (n : ℂ) * (Complex.I * (Complex.arg u / n)) = Complex.arg u * Complex.I := by
      field_simp
    rw [this]
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu1, Complex.ofReal_one, one_mul] at h
    exact h
  have hv1 : ‖v‖ = 1 := by
    rw [hv, Complex.norm_exp]
    simp
  have hua : (u * a).re = ‖a‖ := by
    rw [hu, div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rw [show ((‖a‖ : ℂ) ^ 2) / (‖a‖ : ℂ) = (‖a‖ : ℂ) by field_simp]
    simp
  have hbound : ∀ m : ℕ, (1 - 1 / ((m : ℝ) + 2)) ^ n * ‖a‖ ≤ ‖x‖ ^ 2 := by
    intro m
    set s : ℝ := 1 - 1 / ((m : ℝ) + 2) with hs
    have hs0 : 0 ≤ s := by
      rw [hs, sub_nonneg, div_le_one (by positivity)]; linarith
    have hs1 : s < 1 := by
      rw [hs]; have : 0 < 1 / ((m : ℝ) + 2) := by positivity
      linarith
    have hsv : ‖(s : ℂ) * v‖ < 1 := by
      rw [norm_mul, hv1, mul_one, Complex.norm_real, Real.norm_of_nonneg hs0]
      exact hs1
    have hk := key ((s : ℂ) * v) hsv
    rw [inner_sub_right, inner_smul_right, Complex.sub_re] at hk
    have e1 : (inner ℂ x x).re = ‖x‖ ^ 2 := by
      have := inner_self_eq_norm_sq (𝕜 := ℂ) x
      simpa using this
    have e2 : (((s : ℂ) * v) ^ n * a).re = s ^ n * ‖a‖ := by
      rw [mul_pow, hvn, ← Complex.ofReal_pow, mul_assoc, Complex.re_ofReal_mul, hua]
    rw [e1, ← ha, e2] at hk
    linarith
  have hlim : Filter.Tendsto (fun m : ℕ => (1 - 1 / ((m : ℝ) + 2)) ^ n * ‖a‖) Filter.atTop
      (nhds (1 ^ n * ‖a‖)) := by
    refine ((Filter.Tendsto.pow ?_ n).mul_const ‖a‖)
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Filter.Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have := h.comp (Filter.tendsto_add_atTop_nat 1)
      refine this.congr (fun m => ?_)
      simp only [Function.comp, Nat.cast_add, Nat.cast_one]
      ring
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    simpa using this
  rw [one_pow, one_mul] at hlim
  exact le_of_tendsto' hlim hbound


lemma polar {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (S : Module.End ℂ V)
    (hS : ∀ x : V, ‖inner ℂ x (S x)‖ ≤ ‖x‖ ^ 2) (x y : V) :
    ‖inner ℂ x (S y)‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  set B : V → ℂ := fun v => inner ℂ v (S v) with hB
  have hid : (4 : ℂ) * inner ℂ x (S y) = (B (x + y) - B (x - y)) -
      Complex.I * (B (x + Complex.I • y) - B (x - Complex.I • y)) := by
    simp only [hB, map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hp1 := parallelogram_law_with_norm ℂ x y
  have hp2 := parallelogram_law_with_norm ℂ x (Complex.I • y)
  rw [norm_smul, Complex.norm_I, one_mul] at hp2
  have h4 : ‖(4 : ℂ) * inner ℂ x (S y)‖ ≤ 4 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    rw [hid]
    calc ‖(B (x + y) - B (x - y)) - Complex.I * (B (x + Complex.I • y) - B (x - Complex.I • y))‖
        ≤ ‖B (x + y) - B (x - y)‖ + ‖Complex.I * (B (x + Complex.I • y) - B (x - Complex.I • y))‖ :=
          norm_sub_le _ _
      _ ≤ (‖B (x + y)‖ + ‖B (x - y)‖) + (‖B (x + Complex.I • y)‖ + ‖B (x - Complex.I • y)‖) := by
          rw [norm_mul, Complex.norm_I, one_mul]
          exact add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ ≤ (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) + (‖x + Complex.I • y‖ ^ 2 + ‖x - Complex.I • y‖ ^ 2) :=
          add_le_add (add_le_add (hS _) (hS _)) (add_le_add (hS _) (hS _))
      _ = 4 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by nlinarith [hp1, hp2]
  rw [norm_mul] at h4
  have : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [this] at h4
  linarith

lemma two_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (S : Module.End ℂ V) (hS : ∀ x : V, ‖inner ℂ x (S x)‖ ≤ ‖x‖ ^ 2) (y : V) :
    ‖S y‖ ≤ 2 * ‖y‖ := by
  by_cases hSy : S y = 0
  · rw [hSy, norm_zero]; positivity
  have hpos : 0 < ‖S y‖ := norm_pos_iff.mpr hSy
  set c : ℝ := ‖y‖ / ‖S y‖ with hc
  have h := polar S hS ((c : ℂ) • S y) y
  have hself : ‖inner ℂ (S y) (S y)‖ = ‖S y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  rw [inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real, hself, norm_smul,
    Complex.norm_real] at h
  have hc0 : 0 ≤ c := by positivity
  rw [Real.norm_of_nonneg hc0] at h
  have e1 : c * ‖S y‖ ^ 2 = ‖y‖ * ‖S y‖ := by rw [hc]; field_simp
  have e2 : c * ‖S y‖ = ‖y‖ := by rw [hc]; field_simp
  rw [e1, e2] at h
  by_cases hy : y = 0
  · rw [hy, map_zero, norm_zero]; simp
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have : ‖y‖ * ‖S y‖ ≤ ‖y‖ * (2 * ‖y‖) := by nlinarith
  exact le_of_mul_le_mul_left this hypos

lemma pow_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (r : ℝ) (hr : 0 < r) (hT : ∀ x : V, ‖inner ℂ x (T x)‖ ≤ r * ‖x‖ ^ 2)
    (j : ℕ) : endNorm (T ^ j) ≤ 2 * r ^ j := by
  unfold endNorm
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  show ‖(T ^ j) y‖ ≤ 2 * r ^ j * ‖y‖
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    simp only [pow_zero, Module.End.one_apply, mul_one]
    nlinarith [norm_nonneg y]
  set S : Module.End ℂ V := (r⁻¹ : ℂ) • T with hSdef
  have hS : ∀ x : V, ‖inner ℂ x (S x)‖ ≤ ‖x‖ ^ 2 := by
    intro x
    rw [hSdef, LinearMap.smul_apply, inner_smul_right, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    have := hT x
    rw [inv_mul_le_iff₀ hr]
    exact this
  have hSj : ∀ x : V, ‖inner ℂ x ((S ^ j) x)‖ ≤ ‖x‖ ^ 2 := pearcy S hS j hj
  have hb := two_bound (S ^ j) hSj y
  have hTS : (T ^ j) y = ((r : ℂ) ^ j) • (S ^ j) y := by
    rw [hSdef, _root_.smul_pow, LinearMap.smul_apply, smul_smul, ← mul_pow,
      mul_inv_cancel₀ (by exact_mod_cast hr.ne'), one_pow, one_smul]
  rw [hTS, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
  calc r ^ j * ‖(S ^ j) y‖ ≤ r ^ j * (2 * ‖y‖) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 2 * r ^ j * ‖y‖ := by ring


section Parts

open P7Aux

/-- Part 1: spectral sets give geometric decay of powers. -/
lemma powers_ss {W : Submodule ℂ (EuclideanSpace ℂ (Fin N))} (T : Module.End ℂ W) (K : Set ℂ)
    (c δ : ℝ) (hss : IsSpectralSet (V := W) K c T) (hc : 0 ≤ c) (hδ1 : δ < 1)
    (hK : K ⊆ Metric.closedBall 0 (1 - δ)) (j : ℕ) : endNorm (T ^ j) ≤ c * (1 - δ) ^ j := by
  have e : T ^ j = Polynomial.aeval T ((Polynomial.X : Polynomial ℂ) ^ j) := by
    rw [map_pow, Polynomial.aeval_X]
  rw [e]
  have h1d : 0 ≤ 1 - δ := by linarith
  refine ss_poly T K c hss hc _ _ (pow_nonneg h1d j) (fun w hw => ?_)
  have := hK hw
  rw [Metric.mem_closedBall, dist_zero_right] at this
  simp only [Polynomial.eval_pow, Polynomial.eval_X, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) this j

/-- Part 1(a): numerical range bound gives decay with constant `2 ≤ 1 + √2`. -/
lemma powers_nr {W : Submodule ℂ (EuclideanSpace ℂ (Fin N))} (T : Module.End ℂ W)
    (M : Matrix (Fin N) (Fin N) ℂ)
    (hT : ∀ y : W, ((T y : W) : EuclideanSpace ℂ (Fin N)) = Matrix.toEuclideanLin M y)
    (δ : ℝ) (hδ1 : δ < 1) (hnr : numRange (V := W) T ⊆ Metric.closedBall 0 (1 - δ)) (j : ℕ) :
    endNorm (T ^ j) ≤ (1 + Real.sqrt 2) * (1 - δ) ^ j := by
  have hpt := numRange_pt W T M hT δ hnr
  have hr : 0 < 1 - δ := by linarith
  have hTs : ∀ x : W, ‖inner ℂ x (T x)‖ ≤ (1 - δ) * ‖x‖ ^ 2 := by
    intro x
    rw [Submodule.coe_inner, hT]
    exact hpt x x.2
  have h := pow_bound (V := W) T (1 - δ) hr hTs j
  have hs : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hp : 0 ≤ (1 - δ) ^ j := pow_nonneg hr.le j
  nlinarith

end Parts


section Eig

open P7Aux

lemma outInv_eq (A : Matrix (Fin N) (Fin N) ℂ) (P B : Matrix (Fin N) (Fin N) ℂ)
    (hPP : P * P = P) (hAB : A * B = 1 - P) (hBP : B * P = 0) (hPB : P * B = 0) :
    outInv A P = B := by
  have hM : (A * (1 - P) + P) * (P + B) = 1 := by
    have e : (A * (1 - P) + P) * (P + B) = A * P - A * (P * P) + (A * B - A * (P * B)) + P * P +
        P * B := by noncomm_ring
    rw [e, hPP, hPB, hAB]
    noncomm_ring
  have hMi : (A * (1 - P) + P)⁻¹ = P + B := Matrix.inv_eq_right_inv hM
  unfold outInv
  rw [hMi]
  have e2 : (P + B) * (1 - P) = P - P * P + (B - B * P) := by noncomm_ring
  rw [e2, hPP, hBP]
  abel

/-- Coordinatewise decay along a convergent-to-zero sequence of matrices. -/
lemma tendsto_mulVec (C : ℕ → Matrix (Fin N) (Fin N) ℂ)
    (hC : ∀ a b, Filter.Tendsto (fun k => C k a b) Filter.atTop (nhds 0))
    (v : EuclideanSpace ℂ (Fin N)) (l : Fin N) :
    Filter.Tendsto (fun k => (Matrix.toEuclideanLin (C k) v) l) Filter.atTop (nhds 0) := by
  have : (fun k => (Matrix.toEuclideanLin (C k) v) l) = fun k => ∑ m, C k l m * v m := by
    funext k
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [this]
  have := tendsto_finset_sum (Finset.univ : Finset (Fin N)) (fun m _ => (hC l m).mul_const (v m))
  simpa using this

lemma norm_lt_one_of_tendsto (μ : ℂ) (v : EuclideanSpace ℂ (Fin N)) (hv : v ≠ 0)
    (h : ∀ l, Filter.Tendsto (fun k : ℕ => μ ^ k * v l) Filter.atTop (nhds 0)) : ‖μ‖ < 1 := by
  obtain ⟨l, hl⟩ : ∃ l, v l ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv (by ext l; simp [hc l])
  have h1 := (h l).mul_const (v l)⁻¹
  simp only [zero_mul] at h1
  have h2 : Filter.Tendsto (fun k : ℕ => μ ^ k) Filter.atTop (nhds 0) := by
    refine h1.congr (fun k => ?_)
    field_simp
  by_contra hc
  push Not at hc
  have h3 := h2.norm
  rw [norm_zero] at h3
  have h4 : ∀ᶠ k in Filter.atTop, ‖μ ^ k‖ < 1 / 2 := h3 (Iio_mem_nhds (by norm_num))
  obtain ⟨k, hk⟩ := h4.exists
  rw [norm_pow] at hk
  have : 1 ≤ ‖μ‖ ^ k := one_le_pow₀ hc
  linarith

lemma eig_in_lt (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (μ : ℂ)
    (v : EuclideanSpace ℂ (Fin N)) (hv : v ≠ 0)
    (hPv : Matrix.toEuclideanLin (rieszCircle A) v = v)
    (hAv : Matrix.toEuclideanLin A v = μ • v) : ‖μ‖ < 1 := by
  obtain ⟨h11, -, -⟩ := QObliqueEig.lemma_11 A hA
  have hdec : ∀ a b, Filter.Tendsto (fun k : ℕ => fourierRes A ((k + 1 : ℕ) : ℤ) a b)
      Filter.atTop (nhds 0) := by
    intro a b
    have hs := L10Aux.summable_fourier A hA a b
    have hinj : Function.Injective (fun k : ℕ => ((k + 1 : ℕ) : ℤ)) := by
      intro x y hxy; simp at hxy; exact hxy
    exact (hs.comp_injective hinj).tendsto_atTop_zero
  have hpow : ∀ k : ℕ, Matrix.toEuclideanLin (fourierRes A ((k + 1 : ℕ) : ℤ)) v =
      μ ^ (k + 1) • v := by
    intro k
    rw [h11 (k + 1) (by omega)]
    induction k with
    | zero =>
      rw [zero_add, pow_one, pow_one, act_mul, hPv, hAv]
    | succ k ih =>
      rw [pow_succ, act_mul, act_mul A (rieszCircle A) v, hPv, hAv, map_smul, ih, smul_smul,
        ← pow_succ']
  apply norm_lt_one_of_tendsto μ v hv
  intro l
  have h1 := tendsto_mulVec (fun k => fourierRes A ((k + 1 : ℕ) : ℤ)) hdec v l
  have h2 : Filter.Tendsto (fun k : ℕ => μ ^ (k + 1) * v l) Filter.atTop (nhds 0) := by
    refine h1.congr (fun k => ?_)
    rw [hpow k]
    rfl
  have h3 := h2.const_mul μ⁻¹
  by_cases hμ : μ = 0
  · rw [hμ]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [zero_pow (by omega), zero_mul]
  · rw [mul_zero] at h3
    refine h3.congr (fun k => ?_)
    rw [pow_succ]
    field_simp

lemma eig_out_gt (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (μ : ℂ)
    (v : EuclideanSpace ℂ (Fin N)) (hv : v ≠ 0)
    (hPv : Matrix.toEuclideanLin (rieszCircle A) v = 0)
    (hAv : Matrix.toEuclideanLin A v = μ • v) : 1 < ‖μ‖ := by
  obtain ⟨hPP, hAP, B, hBA, hAB, hBP, hPB⟩ := proj_facts A hA
  obtain ⟨-, -, h13⟩ := QObliqueEig.lemma_11 A hA
  rw [outInv_eq A (rieszCircle A) B hPP hAB hBP hPB] at h13
  have hBAv : Matrix.toEuclideanLin B (Matrix.toEuclideanLin A v) = v := by
    rw [← act_mul, hBA, act_sub, act_one, hPv, sub_zero]
  rw [hAv, map_smul] at hBAv
  have hμ0 : μ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hBAv; exact hv hBAv.symm
  have hBv : Matrix.toEuclideanLin B v = μ⁻¹ • v := by
    rw [← hBAv, smul_smul, inv_mul_cancel₀ hμ0, one_smul, hBAv]
  have hpow : ∀ k : ℕ, Matrix.toEuclideanLin (fourierRes A (-((k + 1 : ℕ) : ℤ))) v =
      -(μ⁻¹ ^ (k + 1) • v) := by
    intro k
    rw [h13 (k + 1) (by omega), map_neg, LinearMap.neg_apply]
    congr 1
    induction k with
    | zero => rw [zero_add, pow_one, pow_one, hBv]
    | succ k ih => rw [pow_succ, act_mul, hBv, map_smul, ih, smul_smul, ← pow_succ']
  have hdec : ∀ a b, Filter.Tendsto (fun k : ℕ => fourierRes A (-((k + 1 : ℕ) : ℤ)) a b)
      Filter.atTop (nhds 0) := by
    intro a b
    have hs := L10Aux.summable_fourier A hA a b
    have hinj : Function.Injective (fun k : ℕ => -((k + 1 : ℕ) : ℤ)) := by
      intro x y hxy; simp at hxy; exact hxy
    exact (hs.comp_injective hinj).tendsto_atTop_zero
  have hlt : ‖μ⁻¹‖ < 1 := by
    apply norm_lt_one_of_tendsto μ⁻¹ v hv
    intro l
    have h1 := tendsto_mulVec (fun k => fourierRes A (-((k + 1 : ℕ) : ℤ))) hdec v l
    have h2 : Filter.Tendsto (fun k : ℕ => -(μ⁻¹ ^ (k + 1) * v l)) Filter.atTop (nhds 0) := by
      refine h1.congr (fun k => ?_)
      rw [hpow k]
      rfl
    have h3 := (h2.neg.const_mul μ)
    simp only [neg_neg, neg_zero, mul_zero] at h3
    refine h3.congr (fun k => ?_)
    rw [pow_succ']
    field_simp
  rw [norm_inv] at hlt
  have hpos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
  rw [inv_lt_one₀ hpos] at hlt
  exact hlt

end Eig


section Diag

open P7Aux

lemma diag_pow {W : Submodule ℂ (EuclideanSpace ℂ (Fin N))} (T : Module.End ℂ W)
    (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) ≃ₗ[ℂ] W) (d : Fin (Module.finrank ℂ W) → ℂ)
    (he : ∀ i, T (e (EuclideanSpace.single i 1)) = d i • e (EuclideanSpace.single i 1))
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hd : ∀ i, ‖d i‖ ≤ ρ) (j : ℕ) :
    endNorm (T ^ j) ≤ linNorm (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →ₗ[ℂ] W) *
      linNorm (e.symm : W →ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) * ρ ^ j := by
  set D : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) :=
    Matrix.toEuclideanLin (Matrix.diagonal d) with hD
  have hDapp : ∀ a : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)), ∀ i, (D a) i = d i * a i := by
    intro a i
    simp [hD, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hTe : T ∘ₗ (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →ₗ[ℂ] W) =
      (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →ₗ[ℂ] W) ∘ₗ D := by
    apply (EuclideanSpace.basisFun (Fin (Module.finrank ℂ W)) ℂ).toBasis.ext
    intro i
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearEquiv.coe_coe]
    rw [he i]
    have : D (EuclideanSpace.single i 1) = d i • EuclideanSpace.single i 1 := by
      ext l
      rw [hDapp]
      by_cases hil : l = i
      · subst hil; simp
      · simp [hil]
    rw [this, map_smul]
  have hTj : ∀ (k : ℕ) (a : EuclideanSpace ℂ (Fin (Module.finrank ℂ W))),
      (T ^ k) (e a) = e ((D ^ k) a) := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
      exact LinearMap.congr_fun hTe _
  have hDj : ∀ (k : ℕ) (a : EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) (i : Fin (Module.finrank ℂ W)),
      ((D ^ k) a) i = d i ^ k * a i := by
    intro k
    induction k with
    | zero => intro a i; simp
    | succ k ih =>
      intro a i
      rw [pow_succ', Module.End.mul_apply, hDapp, ih, pow_succ]
      ring
  have hDn : ∀ a : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)), ‖(D ^ j) a‖ ≤ ρ ^ j * ‖a‖ := by
    intro a
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    have hsum : ∑ i, ‖((D ^ j) a) i‖ ^ 2 ≤ (ρ ^ j) ^ 2 * ∑ i, ‖a i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [hDj, norm_mul, norm_pow]
      have h1 : ‖d i‖ ^ j ≤ ρ ^ j := pow_le_pow_left₀ (norm_nonneg _) (hd i) j
      have h2 : ‖d i‖ ^ j * ‖a i‖ ≤ ρ ^ j * ‖a i‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      have h3 := pow_le_pow_left₀ (by positivity) h2 2
      nlinarith
    calc Real.sqrt (∑ i, ‖((D ^ j) a) i‖ ^ 2) ≤ Real.sqrt ((ρ ^ j) ^ 2 * ∑ i, ‖a i‖ ^ 2) :=
          Real.sqrt_le_sqrt hsum
      _ = ρ ^ j * Real.sqrt (∑ i, ‖a i‖ ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hL1 : 0 ≤ linNorm (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →ₗ[ℂ] W) := by
    unfold linNorm; exact ContinuousLinearMap.opNorm_nonneg _
  have hL2 : 0 ≤ linNorm (e.symm : W →ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) := by
    unfold linNorm; exact ContinuousLinearMap.opNorm_nonneg _
  unfold endNorm
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  show ‖(T ^ j) y‖ ≤ _
  have h1 : (T ^ j) y = e ((D ^ j) (e.symm y)) := by
    have := hTj j (e.symm y)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this
  rw [h1]
  calc ‖e ((D ^ j) (e.symm y))‖
      ≤ linNorm (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →ₗ[ℂ] W) *
          ‖(D ^ j) (e.symm y)‖ := linNorm_le _ _
    _ ≤ linNorm (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →ₗ[ℂ] W) *
          (ρ ^ j * ‖e.symm y‖) := mul_le_mul_of_nonneg_left (hDn _) hL1
    _ ≤ linNorm (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →ₗ[ℂ] W) *
          (ρ ^ j * (linNorm (e.symm : W →ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) *
            ‖e (e.symm y)‖)) := by
        apply mul_le_mul_of_nonneg_left _ hL1
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [LinearEquiv.apply_symm_apply]
        exact linNorm_le (e.symm : W →ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) y
    _ = _ := by rw [LinearEquiv.apply_symm_apply]; ring

end Diag


section Part1b

open P7Aux

lemma e_single_ne {W : Submodule ℂ (EuclideanSpace ℂ (Fin N))}
    (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) ≃ₗ[ℂ] W) (i : Fin (Module.finrank ℂ W)) :
    ((e (EuclideanSpace.single i 1) : W) : EuclideanSpace ℂ (Fin N)) ≠ 0 := by
  intro h0
  have : e (EuclideanSpace.single i 1) = 0 := Subtype.ext h0
  have h1 := congrArg e.symm this
  rw [LinearEquiv.symm_apply_apply, map_zero] at h1
  have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) => v i) h1
  simp at h2

lemma part1b (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (κ δe : ℝ) (hδ0 : 0 < δe)
    (hδ1 : δe ≤ 1) (hdiag : BlocksDiag A (rieszCircle A) κ) (hgap : EigGapLB A δe) (j : ℕ) :
    endNorm (V := inSub (rieszCircle A)) (inRestr A (rieszCircle A) ^ j) ≤ κ * (1 - δe / 2) ^ j ∧
    endNorm (V := outSub (rieszCircle A)) (outRestrInv A (rieszCircle A) ^ j) ≤
      κ * (1 - δe / 2) ^ j := by
  obtain ⟨hPP, hAP, B, hBA, hAB, hBP, hPB⟩ := proj_facts A hA
  set P := rieszCircle A with hPdef
  have hρ : 0 ≤ 1 - δe / 2 := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨e, d, he, hκ⟩ := hdiag.1
    have hd : ∀ i, ‖d i‖ ≤ 1 - δe / 2 := by
      intro i
      set v := ((e (EuclideanSpace.single i 1) : inSub P) : EuclideanSpace ℂ (Fin N)) with hv
      have hv0 : v ≠ 0 := e_single_ne e i
      have hPv : Matrix.toEuclideanLin P v = v := (mem_in_iff P hPP v).mp (e _).2
      have hAv : Matrix.toEuclideanLin A v = d i • v := by
        rw [hv, ← inRestr_apply A P hPP hAP, he i]
        rfl
      have hlt := eig_in_lt A hA (d i) v hv0 hPv hAv
      have hg := hgap _ (eig_mem_spectrum A (d i) v hv0 hAv)
      rw [abs_of_neg (by linarith)] at hg
      linarith
    have h := diag_pow (inRestr A P) e d he (1 - δe / 2) hρ hd j
    calc endNorm (inRestr A P ^ j) ≤ _ := h
      _ ≤ κ * (1 - δe / 2) ^ j := mul_le_mul_of_nonneg_right hκ (pow_nonneg hρ j)
  · obtain ⟨e, d, he, hκ⟩ := hdiag.2
    have hTS : outRestrInv A P * outRestr A P = 1 := by
      refine LinearMap.ext (fun y => Subtype.ext ?_)
      show ((outRestrInv A P (outRestr A P y) : outSub P) : EuclideanSpace ℂ (Fin N)) =
        (y : EuclideanSpace ℂ (Fin N))
      rw [outRestrInv_apply A P B hPP hAP hBA hAB hPB, outRestr_apply A P hPP hAP, ← act_mul, hBA,
        act_sub, act_one, (mem_out_iff P hPP _).mp y.2, sub_zero]
    have hd1 : ∀ i, 1 + δe ≤ ‖d i‖ := by
      intro i
      set v := ((e (EuclideanSpace.single i 1) : outSub P) : EuclideanSpace ℂ (Fin N)) with hv
      have hv0 : v ≠ 0 := e_single_ne e i
      have hPv : Matrix.toEuclideanLin P v = 0 := (mem_out_iff P hPP v).mp (e _).2
      have hAv : Matrix.toEuclideanLin A v = d i • v := by
        rw [hv, ← outRestr_apply A P hPP hAP, he i]
        rfl
      have hgt := eig_out_gt A hA (d i) v hv0 hPv hAv
      have hg := hgap _ (eig_mem_spectrum A (d i) v hv0 hAv)
      rw [abs_of_pos (by linarith)] at hg
      linarith
    have hdne : ∀ i, d i ≠ 0 := by
      intro i h0
      have := hd1 i
      rw [h0, norm_zero] at this
      linarith
    have he' : ∀ i, outRestrInv A P (e (EuclideanSpace.single i 1)) =
        (d i)⁻¹ • e (EuclideanSpace.single i 1) := by
      intro i
      have h1 : e (EuclideanSpace.single i 1) =
          outRestrInv A P (outRestr A P (e (EuclideanSpace.single i 1))) := by
        rw [← Module.End.mul_apply, hTS, Module.End.one_apply]
      rw [he i, map_smul] at h1
      conv_rhs => rw [h1]
      rw [smul_smul, inv_mul_cancel₀ (hdne i), one_smul]
    have hd : ∀ i, ‖(d i)⁻¹‖ ≤ 1 - δe / 2 := by
      intro i
      rw [norm_inv]
      have hpos : 0 < ‖d i‖ := by have := hd1 i; linarith
      rw [inv_le_iff_one_le_mul₀ hpos]
      have := hd1 i
      nlinarith
    have h := diag_pow (outRestrInv A P) e (fun i => (d i)⁻¹) he' (1 - δe / 2) hρ hd j
    calc endNorm (outRestrInv A P ^ j) ≤ _ := h
      _ ≤ κ * (1 - δe / 2) ^ j := mul_le_mul_of_nonneg_right hκ (pow_nonneg hρ j)

end Part1b


section Part2

open P7Aux

lemma spec_one_sub_le (P : Matrix (Fin N) (Fin N) ℂ) (hPP : P * P = P) (hP0 : P ≠ 0) :
    specNorm (1 - P) ≤ specNorm P := by
  by_cases h1 : P = 1
  · rw [h1, sub_self]
    have : specNorm (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by unfold specNorm; simp
    rw [this]
    exact norm_nonneg _
  · rw [QObliqueEig.lemma_8 P hPP hP0 h1]

lemma coef_bound (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (hP0 : rieszCircle A ≠ 0)
    (c δ : ℝ) (hc : 1 ≤ c)
    (h78 : ∀ j : ℕ, endNorm (V := inSub (rieszCircle A)) (inRestr A (rieszCircle A) ^ j) ≤
        c * (1 - δ) ^ j ∧
      endNorm (V := outSub (rieszCircle A)) (outRestrInv A (rieszCircle A) ^ j) ≤ c * (1 - δ) ^ j)
    (k : ℤ) (v : EuclideanSpace ℂ (Fin N)) :
    ‖Matrix.toEuclideanLin (fourierRes A k) v‖ ≤
      c * (1 - δ) ^ k.natAbs * specNorm (rieszCircle A) * ‖v‖ := by
  obtain ⟨hPP, hAP, B, hBA, hAB, hBP, hPB⟩ := proj_facts A hA
  obtain ⟨h11, h12, h13⟩ := QObliqueEig.lemma_11 A hA
  rw [outInv_eq A (rieszCircle A) B hPP hAB hBP hPB] at h13
  set P := rieszCircle A with hPdef
  have hPn : 0 ≤ specNorm P := norm_nonneg _
  have hvn : 0 ≤ ‖v‖ := norm_nonneg _
  rcases k with k | k
  · rcases k with _ | k
    · simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Int.natAbs_zero, pow_zero, mul_one]
      rw [h12]
      calc ‖Matrix.toEuclideanLin P v‖ ≤ specNorm P * ‖v‖ := act_le P v
        _ ≤ c * specNorm P * ‖v‖ := by
          have := mul_nonneg hPn hvn
          nlinarith
    · -- positive index
      have hmem : Matrix.toEuclideanLin P v ∈ inSub P := by
        rw [mem_in_iff P hPP, ← act_mul, hPP]
      have hrep : ∀ j : ℕ, Matrix.toEuclideanLin ((A * P) ^ (j + 1)) v =
          ((((inRestr A P) ^ (j + 1)) ⟨Matrix.toEuclideanLin P v, hmem⟩ : inSub P) :
            EuclideanSpace ℂ (Fin N)) := by
        intro j
        induction j with
        | zero =>
          rw [zero_add, pow_one, pow_one, act_mul, inRestr_apply A P hPP hAP]
        | succ j ih =>
          rw [pow_succ' (A * P) (j + 1), act_mul, ih, pow_succ' (inRestr A P) (j + 1),
            Module.End.mul_apply, inRestr_apply A P hPP hAP, act_mul,
            (mem_in_iff P hPP _).mp (Submodule.coe_mem _)]
      have hk : (Int.ofNat (k + 1)) = ((k + 1 : ℕ) : ℤ) := rfl
      rw [hk, h11 (k + 1) (by omega), hrep k, Int.natAbs_natCast]
      calc ‖((((inRestr A P) ^ (k + 1)) ⟨Matrix.toEuclideanLin P v, hmem⟩ : inSub P) :
            EuclideanSpace ℂ (Fin N))‖
          = ‖(((inRestr A P) ^ (k + 1)) ⟨Matrix.toEuclideanLin P v, hmem⟩ : inSub P)‖ := rfl
        _ ≤ endNorm ((inRestr A P) ^ (k + 1)) * ‖(⟨Matrix.toEuclideanLin P v, hmem⟩ : inSub P)‖ :=
          endNorm_le_apply _ _
        _ ≤ c * (1 - δ) ^ (k + 1) * (specNorm P * ‖v‖) := by
          have hen : 0 ≤ endNorm ((inRestr A P) ^ (k + 1)) := by
            unfold endNorm; exact ContinuousLinearMap.opNorm_nonneg _
          apply mul_le_mul (h78 (k + 1)).1 _ (norm_nonneg _) (le_trans hen (h78 (k + 1)).1)
          exact act_le P v
        _ = c * (1 - δ) ^ (k + 1) * specNorm P * ‖v‖ := by ring
  · -- negative index
    have hmem : Matrix.toEuclideanLin (1 - P) v ∈ outSub P := by
      rw [mem_out_iff P hPP, ← act_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, map_zero,
        LinearMap.zero_apply]
    have hBfix : B * (1 - P) = B := by rw [Matrix.mul_sub, Matrix.mul_one, hBP, sub_zero]
    have hrep : ∀ j : ℕ, Matrix.toEuclideanLin (B ^ (j + 1)) v =
        ((((outRestrInv A P) ^ (j + 1)) ⟨Matrix.toEuclideanLin (1 - P) v, hmem⟩ : outSub P) :
          EuclideanSpace ℂ (Fin N)) := by
      intro j
      induction j with
      | zero =>
        rw [zero_add, pow_one, pow_one, outRestrInv_apply A P B hPP hAP hBA hAB hPB, ← act_mul,
          hBfix]
      | succ j ih =>
        rw [pow_succ' B (j + 1), act_mul, ih, pow_succ' (outRestrInv A P) (j + 1),
          Module.End.mul_apply, outRestrInv_apply A P B hPP hAP hBA hAB hPB]
    have hk : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
    rw [hk, h13 (k + 1) (by omega), map_neg, LinearMap.neg_apply, norm_neg, hrep k]
    have hnat : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by rw [Int.natAbs_neg, Int.natAbs_natCast]
    rw [hnat]
    calc ‖((((outRestrInv A P) ^ (k + 1)) ⟨Matrix.toEuclideanLin (1 - P) v, hmem⟩ : outSub P) :
          EuclideanSpace ℂ (Fin N))‖
        = ‖(((outRestrInv A P) ^ (k + 1)) ⟨Matrix.toEuclideanLin (1 - P) v, hmem⟩ : outSub P)‖ := rfl
      _ ≤ endNorm ((outRestrInv A P) ^ (k + 1)) *
          ‖(⟨Matrix.toEuclideanLin (1 - P) v, hmem⟩ : outSub P)‖ := endNorm_le_apply _ _
      _ ≤ c * (1 - δ) ^ (k + 1) * (specNorm P * ‖v‖) := by
        have hen : 0 ≤ endNorm ((outRestrInv A P) ^ (k + 1)) := by
          unfold endNorm; exact ContinuousLinearMap.opNorm_nonneg _
        apply mul_le_mul (h78 (k + 1)).2 _ (norm_nonneg _) (le_trans hen (h78 (k + 1)).2)
        calc ‖(⟨Matrix.toEuclideanLin (1 - P) v, hmem⟩ : outSub P)‖
            = ‖Matrix.toEuclideanLin (1 - P) v‖ := rfl
          _ ≤ specNorm (1 - P) * ‖v‖ := act_le _ v
          _ ≤ specNorm P * ‖v‖ :=
              mul_le_mul_of_nonneg_right (spec_one_sub_le P hPP hP0) hvn
      _ = c * (1 - δ) ^ (k + 1) * specNorm P * ‖v‖ := by ring

end Part2


section Modes

open P7Aux

/-- Evaluation at a vector as a continuous linear map on matrices. -/
noncomputable def evalAt (v : EuclideanSpace ℂ (Fin N)) :
    Matrix (Fin N) (Fin N) ℂ →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => Matrix.toEuclideanLin M v
      map_add' := fun M M' => by rw [map_add, LinearMap.add_apply]
      map_smul' := fun c M => by rw [map_smul, LinearMap.smul_apply]; rfl }

lemma evalAt_apply (v : EuclideanSpace ℂ (Fin N)) (M : Matrix (Fin N) (Fin N) ℂ) :
    evalAt v M = Matrix.toEuclideanLin M v := rfl

lemma part2modes (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) (c δ : ℝ) (hc : 1 ≤ c)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hP0 : rieszCircle A ≠ 0)
    (h78 : ∀ j : ℕ, endNorm (V := inSub (rieszCircle A)) (inRestr A (rieszCircle A) ^ j) ≤
        c * (1 - δ) ^ j ∧
      endNorm (V := outSub (rieszCircle A)) (outRestrInv A (rieszCircle A) ^ j) ≤ c * (1 - δ) ^ j)
    (n : ℕ) (hn : (1 / δ) * Real.log (2 * c) ≤ n) :
    specNorm (dftRes A n 0 - rieszCircle A) ≤ 4 * c * (1 - δ) ^ n * specNorm (rieszCircle A) ∧
      ∀ m : ℕ, m < n → specNorm (dftRes A n m) ≤ 4 * c * specNorm (rieszCircle A) := by
  set P := rieszCircle A with hPdef
  have hPn : 0 ≤ specNorm P := norm_nonneg _
  have hc0 : 0 < c := by linarith
  have hlog : 0 < Real.log (2 * c) := Real.log_pos (by linarith)
  have hnpos : 0 < n := by
    have : 0 < (1 / δ) * Real.log (2 * c) := by positivity
    exact_mod_cast (lt_of_lt_of_le this hn)
  set r : ℝ := (1 - δ) ^ n with hr
  have h1d : 0 ≤ 1 - δ := by linarith
  have hr0 : 0 ≤ r := pow_nonneg h1d n
  have hrc : r ≤ 1 / (2 * c) := by
    have e1 : 1 - δ ≤ Real.exp (-δ) := by have := Real.add_one_le_exp (-δ); linarith
    have e2 : r ≤ Real.exp (-δ) ^ n := pow_le_pow_left₀ h1d e1 n
    rw [← Real.exp_nat_mul] at e2
    have e3 : (n : ℝ) * (-δ) ≤ -Real.log (2 * c) := by
      have := mul_le_mul_of_nonneg_left hn hδ0.le
      rw [← mul_assoc, mul_one_div_cancel hδ0.ne', one_mul] at this
      nlinarith
    have e4 : Real.exp ((n : ℝ) * (-δ)) ≤ Real.exp (-Real.log (2 * c)) := Real.exp_le_exp.mpr e3
    rw [Real.exp_neg, Real.exp_log (by linarith)] at e4
    rw [one_div]
    linarith
  have hr2 : r ≤ 1 / 2 := by
    have : 1 / (2 * c) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    linarith
  have hr1 : r < 1 := by linarith
  have hgeo := hasSum_geometric_of_lt_one hr0 hr1
  -- the vector-level series
  have hser : ∀ (m : ℤ) (v : EuclideanSpace ℂ (Fin N)),
      HasSum (fun q : ℤ => Matrix.toEuclideanLin (fourierRes A (m + q * n)) v)
        (Matrix.toEuclideanLin (dftRes A n m) v) := by
    intro m v
    exact (QObliqueEig.lemma_10 A hA n hnpos m).mapL (evalAt v)
  have hcb := coef_bound A hA hP0 c δ hc h78
  refine ⟨?_, ?_⟩
  · -- `S_0 - Π`
    unfold specNorm
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    show ‖Matrix.toEuclideanLin (dftRes A n 0 - P) v‖ ≤ _
    set K := c * specNorm P * ‖v‖ with hK
    have hK0 : 0 ≤ K := by positivity
    set f : ℤ → EuclideanSpace ℂ (Fin N) :=
      fun q => Matrix.toEuclideanLin (fourierRes A (0 + q * n)) v with hf
    have hf0 : f 0 = Matrix.toEuclideanLin P v := by
      rw [hf]; simp only [zero_mul, add_zero]
      rw [(QObliqueEig.lemma_11 A hA).2.1]
    have hS : HasSum (Function.update f 0 0)
        (0 - f 0 + Matrix.toEuclideanLin (dftRes A n 0) v) := (hser 0 v).update 0 0
    set g₀ : ℤ → ℝ := fun q => K * r ^ q.natAbs with hg₀
    have hg₀sum : HasSum g₀ (K * (1 - r)⁻¹ + K * r * (1 - r)⁻¹) := by
      apply HasSum.of_nat_of_neg_add_one
      · have := hgeo.mul_left K
        refine this.congr_fun (fun j => ?_)
        simp [hg₀]
      · have := (hgeo.mul_left (K * r))
        refine this.congr_fun (fun j => ?_)
        simp only [hg₀]
        rw [show (-((j : ℤ) + 1)).natAbs = j + 1 by omega, pow_succ]
        ring
    have hg := hg₀sum.update 0 0
    have hbound : ∀ q, ‖Function.update f 0 0 q‖ ≤ Function.update g₀ 0 0 q := by
      intro q
      by_cases hq : q = 0
      · subst hq; simp
      · rw [Function.update_of_ne hq, Function.update_of_ne hq]
        have := hcb (0 + q * n) v
        refine this.trans (le_of_eq ?_)
        simp only [hg₀, hK, hr]
        rw [show ((0 : ℤ) + q * (n : ℤ)).natAbs = q.natAbs * n by
          rw [zero_add, Int.natAbs_mul, Int.natAbs_natCast], pow_mul']
        ring
    have hle := hS.norm_le_of_bounded hg hbound
    have hval : (0 : ℝ) - g₀ 0 + (K * (1 - r)⁻¹ + K * r * (1 - r)⁻¹) = 2 * K * r * (1 - r)⁻¹ := by
      have h1r : (1 - r) ≠ 0 := by linarith
      simp only [hg₀, Int.natAbs_zero, pow_zero, mul_one]
      field_simp
      ring
    rw [hval] at hle
    have hsub : Matrix.toEuclideanLin (dftRes A n 0 - P) v =
        (0 : EuclideanSpace ℂ (Fin N)) - f 0 + Matrix.toEuclideanLin (dftRes A n 0) v := by
      rw [hf0, act_sub]
      abel
    rw [hsub]
    calc ‖(0 : EuclideanSpace ℂ (Fin N)) - f 0 + Matrix.toEuclideanLin (dftRes A n 0) v‖
        ≤ 2 * K * r * (1 - r)⁻¹ := hle
      _ ≤ 4 * K * r := by
          have h1r : 0 < 1 - r := by linarith
          rw [mul_inv_le_iff₀ h1r]
          nlinarith [mul_nonneg (mul_nonneg hK0 hr0) (show (0:ℝ) ≤ 1 - 2 * r by linarith)]
      _ = 4 * c * (1 - δ) ^ n * specNorm P * ‖v‖ := by rw [hK, hr]; ring
  · intro m hm
    unfold specNorm
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    show ‖Matrix.toEuclideanLin (dftRes A n m) v‖ ≤ _
    set K := c * specNorm P * ‖v‖ with hK
    have hK0 : 0 ≤ K := by positivity
    set g : ℤ → ℝ := fun q => K * r ^ (if 0 ≤ q then q.toNat else (-q - 1).toNat) with hgdef
    have hgsum : HasSum g (K * (1 - r)⁻¹ + K * (1 - r)⁻¹) := by
      apply HasSum.of_nat_of_neg_add_one
      · have := hgeo.mul_left K
        refine this.congr_fun (fun j => ?_)
        simp [hgdef]
      · have := hgeo.mul_left K
        refine this.congr_fun (fun j => ?_)
        simp only [hgdef]
        rw [if_neg (by omega), show (-(-((j : ℤ) + 1)) - 1).toNat = j by omega]
    have hbound : ∀ q : ℤ, ‖Matrix.toEuclideanLin (fourierRes A ((m : ℤ) + q * n)) v‖ ≤ g q := by
      intro q
      refine (hcb ((m : ℤ) + q * n) v).trans ?_
      simp only [hgdef, hK]
      have hexp : (1 - δ) ^ ((m : ℤ) + q * n).natAbs ≤
          r ^ (if 0 ≤ q then q.toNat else (-q - 1).toNat) := by
        rw [hr, ← pow_mul]
        apply pow_le_pow_of_le_one h1d (by linarith)
        split_ifs with hq
        · have : ((m : ℤ) + q * n).natAbs = m + q.toNat * n := by
            have h1 : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
            zify
            rw [abs_of_nonneg (by positivity), h1]
          rw [this]
          nlinarith
        · push Not at hq
          have h1 : ((-q - 1).toNat : ℤ) = -q - 1 := Int.toNat_of_nonneg (by omega)
          have hmn : (m : ℤ) < n := by exact_mod_cast hm
          have hneg : (m : ℤ) + q * n < 0 := by nlinarith
          zify
          rw [h1, abs_of_neg hneg]
          nlinarith
      calc c * (1 - δ) ^ ((m : ℤ) + q * n).natAbs * specNorm P * ‖v‖
          = c * specNorm P * ‖v‖ * (1 - δ) ^ ((m : ℤ) + q * n).natAbs := by ring
        _ ≤ c * specNorm P * ‖v‖ * r ^ (if 0 ≤ q then q.toNat else (-q - 1).toNat) :=
            mul_le_mul_of_nonneg_left hexp hK0
    have hle := (hser m v).norm_le_of_bounded hgsum hbound
    calc ‖Matrix.toEuclideanLin (dftRes A n m) v‖ ≤ K * (1 - r)⁻¹ + K * (1 - r)⁻¹ := hle
      _ ≤ 4 * K := by
          have h1r : 0 < 1 - r := by linarith
          have : (1 - r)⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ h1r (by norm_num)]; linarith
          nlinarith
      _ = 4 * c * specNorm P * ‖v‖ := by rw [hK]; ring

end Modes

end C12Aux

namespace L14Aux

open Polynomial

variable {N : ℕ}

/-- The Taylor polynomial of `f` at `μ` of order `< m`. -/
noncomputable def taylor (f : ℂ → ℂ) (m : ℕ) (μ : ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range m, C (iteratedDeriv j f μ / (j.factorial : ℂ)) * (X - C μ) ^ j

lemma taylor_deriv (f : ℂ → ℂ) (m : ℕ) (μ : ℂ) (k : ℕ) (hk : k < m) :
    (derivative^[k] (taylor f m μ)).eval μ = iteratedDeriv k f μ := by
  unfold taylor
  rw [iterate_derivative_sum, eval_finset_sum]
  simp only [iterate_derivative_C_mul, iterate_derivative_X_sub_pow, eval_mul, eval_C,
    eval_pow, eval_sub, eval_X, sub_self, nsmul_eq_mul, eval_natCast]
  rw [Finset.sum_eq_single k]
  · rw [Nat.sub_self, pow_zero, Nat.descFactorial_self]
    have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    field_simp
  · intro j _ hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
      simp
    · rw [zero_pow (by omega)]
      simp
  · intro h
    exact absurd (Finset.mem_range.mpr hk) h

lemma deriv_eval_zero_of_dvd (q : ℂ[X]) (μ : ℂ) (m k : ℕ) (hk : k < m)
    (h : (X - C μ) ^ m ∣ q) : (derivative^[k] q).eval μ = 0 := by
  have h1 := pow_sub_dvd_iterate_derivative_of_pow_dvd k h
  have h2 : (X - C μ) ∣ derivative^[k] q :=
    (dvd_pow_self _ (Nat.sub_ne_zero_of_lt hk)).trans h1
  exact (dvd_iff_isRoot.mp h2)

/-- Existence of a Hermite interpolant on the (finite) spectrum. -/
lemma hermite_exists (A : Matrix (Fin N) (Fin N) ℂ) (f : ℂ → ℂ) (m : ℕ) :
    ∃ p : ℂ[X], ∀ μ ∈ spectrum ℂ A, ∀ k < m,
      (derivative^[k] p).eval μ = iteratedDeriv k f μ := by
  classical
  set S := (Matrix.finite_spectrum A).toFinset with hS
  set I : S → Ideal ℂ[X] := fun μ => Ideal.span {(X - C (μ : ℂ)) ^ m} with hI
  have hcop : Pairwise (Function.onFun IsCoprime I) := by
    intro μ ν hne
    simp only [Function.onFun, hI]
    rw [Ideal.isCoprime_span_singleton_iff]
    apply IsCoprime.pow
    apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    rw [isUnit_iff_ne_zero, sub_ne_zero]
    intro h
    exact hne (Subtype.ext h)
  obtain ⟨p, hp⟩ := Ideal.exists_forall_sub_mem_ideal hcop (fun μ => taylor f m μ)
  refine ⟨p, fun μ hμ k hk => ?_⟩
  have hμS : μ ∈ S := (Matrix.finite_spectrum A).mem_toFinset.mpr hμ
  have h1 := hp ⟨μ, hμS⟩
  simp only [hI, Ideal.mem_span_singleton] at h1
  have h2 := deriv_eval_zero_of_dvd _ μ m k hk h1
  rw [iterate_derivative_sub, eval_sub, sub_eq_zero] at h2
  rw [h2]
  exact taylor_deriv f m μ k hk


section Spec

open P7Aux C12Aux

lemma spectrum_empty_of_zero (A : Matrix (Fin 0) (Fin 0) ℂ) : spectrum ℂ A = ∅ := by
  ext μ
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [spectrum.mem_iff, not_not]
  exact isUnit_of_subsingleton _

lemma matFun_spec (A : Matrix (Fin N) (Fin N) ℂ) (f : ℂ → ℂ) :
    ∃ p : ℂ[X], matFun f A = aeval A p ∧ ∀ μ ∈ spectrum ℂ A, p.eval μ = f μ := by
  classical
  have hex := hermite_exists A f (Fintype.card (Fin N))
  refine ⟨hex.choose, ?_, ?_⟩
  · unfold matFun holCalc
    rw [dif_pos hex]
  · intro μ hμ
    have hN : 0 < Fintype.card (Fin N) := by
      rw [Fintype.card_fin]
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · subst h0
        rw [spectrum_empty_of_zero] at hμ
        exact absurd hμ (Set.notMem_empty _)
      · exact hpos
    have := hex.choose_spec μ hμ 0 hN
    simpa using this

/-- A generalized eigenvector of `A` for `μ` is one of `p(A)` for `p(μ)`. -/
lemma gen_eig_poly (A : Matrix (Fin N) (Fin N) ℂ) (p : ℂ[X]) (μ : ℂ)
    (x : EuclideanSpace ℂ (Fin N)) (k : ℕ)
    (hx : ((Matrix.toEuclideanLin A - μ • (1 : Module.End ℂ (EuclideanSpace ℂ (Fin N)))) ^ k) x = 0) :
    ((Matrix.toEuclideanLin (aeval A p) - p.eval μ •
      (1 : Module.End ℂ (EuclideanSpace ℂ (Fin N)))) ^ k) x = 0 := by
  set T := Matrix.toEuclideanLin A with hT
  have hroot : (p - C (p.eval μ)).IsRoot μ := by simp
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
  have halg : ∀ r : ℂ[X], Matrix.toEuclideanLin (aeval A r) = aeval T r := by
    intro r
    have := Polynomial.aeval_algHom_apply (Matrix.toLpLinAlgEquiv (R := ℂ) (n := Fin N) 2).toAlgHom A r
    exact this.symm
  have hcomm : ∀ a b : ℂ[X], Commute (aeval T a) (aeval T b) := by
    intro a b
    show aeval T a * aeval T b = aeval T b * aeval T a
    rw [← map_mul, ← map_mul, mul_comm]
  have hdec : Matrix.toEuclideanLin (aeval A p) - p.eval μ •
      (1 : Module.End ℂ (EuclideanSpace ℂ (Fin N))) = aeval T (X - C μ) * aeval T q := by
    rw [halg, ← map_mul, ← hq, map_sub, aeval_C, Algebra.algebraMap_eq_smul_one]
  have hXmu : aeval T (X - C μ) = T - μ • (1 : Module.End ℂ (EuclideanSpace ℂ (Fin N))) := by
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  rw [hdec, (hcomm (X - C μ) q).mul_pow, ((hcomm (X - C μ) q).pow_pow k k).eq, Module.End.mul_apply,
    hXmu, hx, map_zero]

/-- Riesz projector of the unit circle on generalized eigenvectors inside the disc. -/
lemma riesz_gen (B : Matrix (Fin N) (Fin N) ℂ) (hB : NoUnitEig B) (ν : ℂ)
    (x : EuclideanSpace ℂ (Fin N)) (k : ℕ)
    (hx : ((Matrix.toEuclideanLin B - ν • (1 : Module.End ℂ (EuclideanSpace ℂ (Fin N)))) ^ k) x = 0) :
    (‖ν‖ < 1 → Matrix.toEuclideanLin (rieszCircle B) x = x) ∧
      (1 < ‖ν‖ → Matrix.toEuclideanLin (rieszCircle B) x = 0) := by
  classical
  obtain ⟨hPP, hBP, -⟩ := proj_facts B hB
  set P := rieszCircle B with hPdef
  set T := Matrix.toEuclideanLin B with hT
  set Pl := Matrix.toEuclideanLin P with hPl
  set S := T - ν • (1 : Module.End ℂ (EuclideanSpace ℂ (Fin N))) with hS
  have hPT : Pl * T = T * Pl := by
    show (Matrix.toLpLinAlgEquiv 2 P) * (Matrix.toLpLinAlgEquiv 2 B) =
      (Matrix.toLpLinAlgEquiv 2 B) * (Matrix.toLpLinAlgEquiv 2 P)
    rw [← map_mul, ← map_mul, hBP]
  have hPS : Pl * S = S * Pl := by
    rw [hS, mul_sub, sub_mul, hPT, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hPSj : ∀ j : ℕ, Pl * S ^ j = S ^ j * Pl := fun j => ((Commute.pow_right hPS j)).eq
  have hPl2 : Pl * Pl = Pl := by
    show (Matrix.toLpLinAlgEquiv 2 P) * (Matrix.toLpLinAlgEquiv 2 P) = Matrix.toLpLinAlgEquiv 2 P
    rw [← map_mul, hPP]
  -- the top nonzero iterate is an eigenvector
  have top : ∀ y : EuclideanSpace ℂ (Fin N), y ≠ 0 → (S ^ k) y = 0 →
      ∃ z : EuclideanSpace ℂ (Fin N), z ≠ 0 ∧ T z = ν • z ∧ ∃ j, z = (S ^ j) y := by
    intro y hy hk
    have hex : ∃ j, (S ^ j) y = 0 := ⟨k, hk⟩
    set j₀ := Nat.find hex with hj₀
    have hj₀0 : j₀ ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      rw [← hj₀, h0, pow_zero, Module.End.one_apply] at this
      exact hy this
    refine ⟨(S ^ (j₀ - 1)) y, ?_, ?_, ⟨j₀ - 1, rfl⟩⟩
    · exact Nat.find_min hex (by omega)
    · have h1 : S ((S ^ (j₀ - 1)) y) = 0 := by
        rw [← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hj₀0)]
        exact Nat.find_spec hex
      rw [hS, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at h1
      exact h1
  refine ⟨fun hν => ?_, fun hν => ?_⟩
  · -- inside
    by_contra hne
    set y := x - Pl x with hy
    have hy0 : y ≠ 0 := fun h => hne (by rw [hy, sub_eq_zero] at h; exact h.symm)
    have hyk : (S ^ k) y = 0 := by
      rw [hy, map_sub, hx, ← Module.End.mul_apply, ← hPSj k, Module.End.mul_apply, hx, map_zero,
        sub_zero]
    obtain ⟨z, hz0, hTz, j, rfl⟩ := top y hy0 hyk
    have hPz : Pl ((S ^ j) y) = 0 := by
      rw [← Module.End.mul_apply, hPSj j, Module.End.mul_apply, hy, map_sub,
        ← Module.End.mul_apply Pl Pl, hPl2, sub_self, map_zero]
    have := eig_out_gt B hB ν _ hz0 hPz hTz
    linarith
  · -- outside
    by_contra hne
    set y := Pl x with hy
    have hyk : (S ^ k) y = 0 := by
      rw [hy, ← Module.End.mul_apply, ← hPSj k, Module.End.mul_apply, hx, map_zero]
    obtain ⟨z, hz0, hTz, j, rfl⟩ := top y hne hyk
    have hPz : Pl ((S ^ j) y) = (S ^ j) y := by
      rw [← Module.End.mul_apply, hPSj j, Module.End.mul_apply, hy, ← Module.End.mul_apply Pl Pl,
        hPl2]
    have := eig_in_lt B hB ν _ hz0 hPz hTz
    linarith

end Spec

end L14Aux

open P7Aux C12Aux L14Aux in
/-- **Lemma 14** (Change of variables; arXiv:2609.40254v1, p. 31). Let `A` be a square matrix with
spectrum split into `Spec_in(A)` and `Spec_out(A) = Spec(A) \ Spec_in(A)`, and `γ` a closed curve
disjoint from `Spec(A)` enclosing `Spec_in(A)` (winding number `1`) but not `Spec_out(A)` (winding
number `0`). Let `S_in`, `S_out` be disjoint open sets covering `Spec_in(A)` and `Spec_out(A)`, and
`f` analytic on `S_in ∪ S_out` with `|f| < 1` on `S_in` and `|f| > 1` on `S_out` (96). Then `f(A)`
(holomorphic functional calculus) has no eigenvalue on the unit circle and (97):
`(1/2πi)∮_γ (wI − A)⁻¹ dw = (1/2πi)∮_{|z|=1} (zI − f(A))⁻¹ dz`. -/
theorem solution {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (Sin : Set ℂ)
    (hSin : Sin ⊆ spectrum ℂ A) (γ : ℝ → ℂ) (hγ : IsLoop γ)
    (havoid : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ spectrum ℂ A)
    (hin : ∀ μ ∈ Sin, windingNumber γ μ = 1)
    (hout : ∀ μ ∈ spectrum ℂ A \ Sin, windingNumber γ μ = 0)
    (Uin Uout : Set ℂ) (hUin : IsOpen Uin) (hUout : IsOpen Uout) (hdisj : Disjoint Uin Uout)
    (hcovin : Sin ⊆ Uin) (hcovout : spectrum ℂ A \ Sin ⊆ Uout) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Uin ∪ Uout)) (hfin : ∀ w ∈ Uin, ‖f w‖ < 1)
    (hfout : ∀ w ∈ Uout, 1 < ‖f w‖) :
    NoUnitEig (matFun f A) ∧ rieszCurve γ A = rieszCircle (matFun f A) := by
  classical
  obtain ⟨p, hmf, hpf⟩ := matFun_spec A f
  have hval : ∀ μ ∈ spectrum ℂ A, (μ ∈ Sin → ‖f μ‖ < 1) ∧ (μ ∉ Sin → 1 < ‖f μ‖) := by
    intro μ hμ
    exact ⟨fun h => hfin μ (hcovin h), fun h => hfout μ (hcovout ⟨hμ, h⟩)⟩
  have hnoB : NoUnitEig (matFun f A) := by
    intro z hz hzs
    rw [hmf] at hzs
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0
      rw [spectrum_empty_of_zero] at hzs
      exact hzs
    · haveI : Nonempty (Fin N) := ⟨⟨0, hpos⟩⟩
      have hnon : (spectrum ℂ A).Nonempty := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A
      rw [spectrum.map_polynomial_aeval_of_nonempty A p hnon] at hzs
      obtain ⟨μ, hμ, rfl⟩ := hzs
      have hz' : ‖p.eval μ‖ = 1 := hz
      rw [hpf μ hμ] at hz'
      by_cases hS : μ ∈ Sin
      · have := (hval μ hμ).1 hS; linarith
      · have := (hval μ hμ).2 hS; linarith
  refine ⟨hnoB, ?_⟩
  obtain ⟨hR1, hrange, hker⟩ := QObliqueEig.lemma_1 A Sin hSin γ hγ havoid hin hout
  set R1 := rieszCurve γ A with hR1def
  set B := matFun f A with hBdef
  set R2 := rieszCircle B with hR2def
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  have htop : x ∈ ⨆ μ : ℂ, Module.End.maxGenEigenspace (Matrix.toLin' A) μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
  refine Submodule.iSup_induction _ (motive := fun x => Matrix.toLin' R1 x = Matrix.toLin' R2 x)
    htop ?_ ?_ ?_
  · intro μ y hy
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hy
    -- the matrix form
    have hkM : ((A - μ • (1 : Matrix (Fin N) (Fin N) ℂ)) ^ k) *ᵥ y = 0 := by
      have e : (Matrix.toLin' A - μ • (1 : Module.End ℂ (Fin N → ℂ))) ^ k =
          Matrix.toLin' ((A - μ • (1 : Matrix (Fin N) (Fin N) ℂ)) ^ k) := by
        rw [show Matrix.toLin' A - μ • (1 : Module.End ℂ (Fin N → ℂ)) =
            Matrix.toLinAlgEquiv' (A - μ • (1 : Matrix (Fin N) (Fin N) ℂ)) by
          rw [map_sub, map_smul, map_one]; rfl]
        rw [← map_pow]
        rfl
      rw [e, Matrix.toLin'_apply] at hk
      exact hk
    have hkE : ((Matrix.toEuclideanLin A - μ • (1 : Module.End ℂ (EuclideanSpace ℂ (Fin N)))) ^ k)
        (WithLp.toLp 2 y) = 0 := by
      have e : (Matrix.toEuclideanLin A - μ • (1 : Module.End ℂ (EuclideanSpace ℂ (Fin N)))) ^ k =
          Matrix.toEuclideanLin ((A - μ • (1 : Matrix (Fin N) (Fin N) ℂ)) ^ k) := by
        rw [show Matrix.toEuclideanLin A - μ • (1 : Module.End ℂ (EuclideanSpace ℂ (Fin N))) =
            Matrix.toLpLinAlgEquiv 2 (A - μ • (1 : Matrix (Fin N) (Fin N) ℂ)) by
          rw [map_sub, map_smul, map_one]; rfl]
        rw [← map_pow]
        rfl
      rw [e]
      show WithLp.toLp 2 (((A - μ • (1 : Matrix (Fin N) (Fin N) ℂ)) ^ k) *ᵥ y) = 0
      rw [hkM]
      rfl
    have hgen := gen_eig_poly A p μ (WithLp.toLp 2 y) k hkE
    rw [← hmf] at hgen
    have hR2fix : ∀ v : Fin N → ℂ, Matrix.toEuclideanLin R2 (WithLp.toLp 2 v) = WithLp.toLp 2 v →
        Matrix.toLin' R2 v = v := by
      intro v hv
      rw [Matrix.toLin'_apply]
      have := congrArg (WithLp.ofLp) hv
      exact this
    have hR2zero : ∀ v : Fin N → ℂ, Matrix.toEuclideanLin R2 (WithLp.toLp 2 v) = 0 →
        Matrix.toLin' R2 v = 0 := by
      intro v hv
      rw [Matrix.toLin'_apply]
      have := congrArg (WithLp.ofLp) hv
      exact this
    by_cases hμ : μ ∈ spectrum ℂ A
    · by_cases hS : μ ∈ Sin
      · -- inside
        have hlt : ‖p.eval μ‖ < 1 := by rw [hpf μ hμ]; exact (hval μ hμ).1 hS
        have h2 := (riesz_gen B hnoB (p.eval μ) (WithLp.toLp 2 y) k hgen).1 hlt
        rw [hR2fix y h2]
        have hmem : y ∈ LinearMap.range (Matrix.toLin' R1) := by
          rw [hrange]
          exact (le_iSup₂ (f := fun μ (_ : μ ∈ Sin) => Module.End.maxGenEigenspace (Matrix.toLin' A) μ) μ hS) hy
        obtain ⟨w, hw⟩ := hmem
        rw [← hw, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, hR1]
      · -- outside
        have hgt : 1 < ‖p.eval μ‖ := by rw [hpf μ hμ]; exact (hval μ hμ).2 hS
        have h2 := (riesz_gen B hnoB (p.eval μ) (WithLp.toLp 2 y) k hgen).2 hgt
        rw [hR2zero y h2]
        have hmem : y ∈ LinearMap.ker (Matrix.toLin' R1) := by
          rw [hker]
          exact (le_iSup₂ (f := fun μ (_ : μ ∈ spectrum ℂ A \ Sin) =>
            Module.End.maxGenEigenspace (Matrix.toLin' A) μ) μ ⟨hμ, hS⟩) hy
        exact hmem
    · -- not an eigenvalue: `y = 0`
      have hu : IsUnit (A - μ • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
        rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hμ
        have := hμ.neg
        rwa [neg_sub] at this
      have huk := hu.pow k
      have hy0 : y = 0 := by
        obtain ⟨u, hu'⟩ := huk
        have := congrArg (fun v => ((u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) *ᵥ v)
          hkM
        simp only [Matrix.mulVec_zero] at this
        rw [← hu', Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
        exact this
      rw [hy0, map_zero, map_zero]
  · rw [map_zero, map_zero]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]
