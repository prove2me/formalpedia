-- Prove2me | solution 1 for SampQueryLB.LSISampling.lemma_8_13
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-11-30T14:49:20.435154+00:00
-- url     : https://prove2.me/submissions/52890dbb-15ab-42fb-b853-d334e4073648
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap
import Theorems.hex_09.hex_3c.Thm_SampQueryLB_LSISampling_lemma_8_2
import Theorems.hex_62.hex_14.Thm_SampQueryLB_LSISampling_basic_properties
import Theorems.hex_d9.hex_2a.Thm_SampQueryLB_LSISampling_lemma_8_5
import Theorems.hex_01.hex_e2.Thm_SampQueryLB_LSISampling_lemma_8_6
import Theorems.hex_71.hex_37.Thm_SampQueryLB_LSISampling_lemma_8_12

/-!
# Lemma 8.13: the global Poincaré inequality for the hidden-cap family

Every measure `π_u` of the hidden-cap family satisfies `PI(c / R_t)`.

The proof is a reduction to the local log-Sobolev inequality (Lemma 8.12) on the ball `B` of
radius `2√d`.

* A log-Sobolev inequality implies the Poincaré inequality with the same constant (linearization
  `f ↦ 1 + ε (f - a)`, `ε → 0`).  Applied to `π_u[·|B]` this controls `∫_B (f - a)² dπ_u`, where
  `a` is the mean of `f` under `π_u[·|B]`.
* A Lyapunov estimate controls the fluctuation outside `B`.  With `w = e^{-3‖x‖²/4 + b_u}` the
  Lebesgue density of `π_u` up to a constant, the divergence of the vector field `x g² w`
  integrates to zero, and outside `B` the drift term `(3/2)‖x‖² - d - ‖x‖²/4` is at least `4d`.
  This gives `∫_{Bᶜ} g² dπ_u ≤ (1/d) ∫ ‖∇g‖² dπ_u + ((8K + 1)/4) ∫_B g² dπ_u`.
* `Var_{π_u}(f) ≤ ∫ (f - a)² dπ_u`, and `1 ≤ c₊ R_t` absorbs the additive constants.
-/

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace SampQueryLB.LSISampling.GlobalPI

section

variable {d : ℕ}

/-! ### Two elementary inequalities for the logarithm -/

theorem log_one_add_ge {y : ℝ} (hy : |y| ≤ 1 / 2) :
    y - y ^ 2 / 2 - 2 * |y| ^ 3 ≤ Real.log (1 + y) := by
  have h1 : |(-y)| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le h1 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, abs_neg] at h
  have e : (1 : ℝ) - -y = 1 + y := by ring
  rw [e] at h
  have ha : 0 ≤ |y| ^ 3 := by positivity
  have h2 : |y| ^ (2 + 1) / (1 - |y|) ≤ 2 * |y| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have e3 : |y| ^ (2 + 1) = |y| ^ 3 := by norm_num
    rw [e3]
    nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ 1 - 2 * |y|)]
  have h3 := (abs_le.mp (h.trans h2)).1
  norm_num at h3
  linarith

theorem sq_mul_log_ge {y : ℝ} (hy : |y| ≤ 1 / 2) :
    2 * y + 3 * y ^ 2 - 10 * |y| ^ 3 ≤ (1 + y) ^ 2 * Real.log ((1 + y) ^ 2) := by
  have h := log_one_add_ge hy
  obtain ⟨h1, h2⟩ := abs_le.mp hy
  have ha : 0 ≤ |y| ^ 3 := by positivity
  have e4 : y ^ 4 = |y| * |y| ^ 3 := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (|y| ^ 2) ^ 2 := by rw [sq_abs]
      _ = |y| * |y| ^ 3 := by ring
  have h4 : y ^ 4 ≤ 1 / 2 * |y| ^ 3 := by
    rw [e4]
    exact mul_le_mul_of_nonneg_right hy ha
  have h5 : (1 + y) ^ 2 ≤ 9 / 4 := by nlinarith
  have h6 : (1 + y) ^ 2 * |y| ^ 3 ≤ 9 / 4 * |y| ^ 3 := mul_le_mul_of_nonneg_right h5 ha
  have h7 : (1 + y) ^ 2 * (2 * (y - y ^ 2 / 2 - 2 * |y| ^ 3)) ≤
      (1 + y) ^ 2 * (2 * Real.log (1 + y)) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have e2 : (1 + y) ^ 2 * (2 * (y - y ^ 2 / 2 - 2 * |y| ^ 3)) =
      2 * y + 3 * y ^ 2 - y ^ 4 - 4 * ((1 + y) ^ 2 * |y| ^ 3) := by ring
  rw [Real.log_pow]
  push_cast
  linarith

/-! ### Bounded measurable functions -/

/-- Bounded measurable functions on a measurable space. -/
structure BM {X : Type*} [MeasurableSpace X] (F : X → ℝ) : Prop where
  meas : Measurable F
  bdd : ∃ C : ℝ, ∀ x, |F x| ≤ C

section BMlemmas

variable {X : Type*} [MeasurableSpace X]

theorem BM.integrable {F : X → ℝ} (hF : BM F) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable F μ := by
  obtain ⟨C, hC⟩ := hF.bdd
  exact Integrable.mono' (integrable_const C) hF.meas.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)

theorem BM.comp {F : X → ℝ} (hF : BM F) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    BM (fun x => φ (F x)) := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨hφ.measurable.comp hF.meas, K, fun x => ?_⟩
  have h := hK (F x) (abs_le.mp (hC x))
  rwa [Real.norm_eq_abs] at h

theorem BM.const (c : ℝ) : BM (fun _ : X => c) := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem BM.add {F G : X → ℝ} (hF : BM F) (hG : BM G) : BM (fun x => F x + G x) := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨C', hC'⟩ := hG.bdd
  exact ⟨hF.meas.add hG.meas, C + C', fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hC' x))⟩

theorem BM.mul {F G : X → ℝ} (hF : BM F) (hG : BM G) : BM (fun x => F x * G x) := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨C', hC'⟩ := hG.bdd
  refine ⟨hF.meas.mul hG.meas, C * C', fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC x) (hC' x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

theorem BM.const_mul (c : ℝ) {F : X → ℝ} (hF : BM F) : BM (fun x => c * F x) :=
  (BM.const c).mul hF

theorem BM.sq {F : X → ℝ} (hF : BM F) : BM (fun x => F x ^ 2) := hF.comp (continuous_pow 2)

theorem BM.mul_log {F : X → ℝ} (hF : BM F) : BM (fun x => F x * Real.log (F x)) :=
  hF.comp Real.continuous_mul_log

theorem BM.indicator {F : X → ℝ} (hF : BM F) {A : Set X} (hA : MeasurableSet A) :
    BM (A.indicator F) := by
  obtain ⟨C, hC⟩ := hF.bdd
  refine ⟨hF.meas.indicator hA, C, fun x => ?_⟩
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]
    exact hC x
  · rw [Set.indicator_of_notMem hx, abs_zero]
    exact (abs_nonneg _).trans (hC x)

end BMlemmas

/-! ### Linearization of the entropy at the constant `1` -/

/-- The entropy of `g` under `μ`, on any measurable space. -/
noncomputable def Ent {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : X → ℝ) : ℝ :=
  ∫ x, g x * Real.log (g x) ∂μ - (∫ x, g x ∂μ) * Real.log (∫ x, g x ∂μ)

theorem ent_eq_Ent (μ : Measure (Point d)) (g : Point d → ℝ) : ent μ g = Ent μ g := rfl

section Linearization

variable {X : Type*} [MeasurableSpace X]

/-- A lower bound for `Ent((1 + ε h)²)` when `h` is bounded with mean zero. -/
theorem ent_lin_ge {μ : Measure X} [IsProbabilityMeasure μ] {h : X → ℝ} (hh : BM h) {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) (hmean : ∫ x, h x ∂μ = 0) {ε : ℝ} (hε : 0 < ε) (hεC : ε * C ≤ 1 / 2) :
    2 * ε ^ 2 * (∫ x, h x ^ 2 ∂μ) - 10 * ε ^ 3 * C ^ 3 - ε ^ 4 * (∫ x, h x ^ 2 ∂μ) ^ 2 ≤
      Ent μ (fun x => (1 + ε * h x) ^ 2) := by
  have hy : ∀ x, |ε * h x| ≤ 1 / 2 := fun x => by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left (hC x) hε.le).trans hεC
  have hF : BM (fun x => (1 + ε * h x) ^ 2) := ((BM.const 1).add (hh.const_mul ε)).sq
  have h2 : BM (fun x => h x ^ 2) := hh.sq
  have h3 : BM (fun x => |h x| ^ 3) := hh.comp ((continuous_abs).pow 3)
  -- the integral of `F log F`
  have i1 : Integrable (fun x => 2 * (ε * h x)) μ := ((hh.const_mul ε).const_mul 2).integrable μ
  have i2 : Integrable (fun x => 3 * (ε * h x) ^ 2) μ :=
    (((hh.const_mul ε).sq).const_mul 3).integrable μ
  have i3 : Integrable (fun x => 10 * |ε * h x| ^ 3) μ :=
    (((hh.const_mul ε).comp ((continuous_abs).pow 3)).const_mul 10).integrable μ
  have i12 : Integrable (fun x => 2 * (ε * h x) + 3 * (ε * h x) ^ 2) μ := i1.add i2
  have i123 : Integrable (fun x => 2 * (ε * h x) + 3 * (ε * h x) ^ 2 - 10 * |ε * h x| ^ 3) μ :=
    i12.sub i3
  have a1 : ∫ x, (2 * (ε * h x) + 3 * (ε * h x) ^ 2 - 10 * |ε * h x| ^ 3) ∂μ ≤
      ∫ x, (1 + ε * h x) ^ 2 * Real.log ((1 + ε * h x) ^ 2) ∂μ :=
    integral_mono i123 (hF.mul_log.integrable μ) fun x => sq_mul_log_ge (hy x)
  have e1 : ∫ x, 2 * (ε * h x) ∂μ = 0 := by
    have e : (fun x => 2 * (ε * h x)) = fun x => (2 * ε) * h x := by funext x; ring
    rw [e, integral_const_mul, hmean, mul_zero]
  have e2 : ∫ x, 3 * (ε * h x) ^ 2 ∂μ = 3 * ε ^ 2 * ∫ x, h x ^ 2 ∂μ := by
    have e : (fun x => 3 * (ε * h x) ^ 2) = fun x => (3 * ε ^ 2) * h x ^ 2 := by funext x; ring
    rw [e, integral_const_mul]
  have e3 : ∫ x, 10 * |ε * h x| ^ 3 ∂μ ≤ 10 * ε ^ 3 * C ^ 3 := by
    have hle : ∀ x, 10 * |ε * h x| ^ 3 ≤ 10 * ε ^ 3 * C ^ 3 := fun x => by
      rw [abs_mul, abs_of_pos hε, mul_pow]
      have := pow_le_pow_left₀ (abs_nonneg (h x)) (hC x) 3
      have hε3 : 0 ≤ ε ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this hε3]
    calc ∫ x, 10 * |ε * h x| ^ 3 ∂μ ≤ ∫ _, 10 * ε ^ 3 * C ^ 3 ∂μ :=
          integral_mono i3 (integrable_const _) hle
      _ = 10 * ε ^ 3 * C ^ 3 := by simp
  rw [integral_sub i12 i3, integral_add i1 i2, e1, e2] at a1
  -- the integral of `F`
  have e4 : ∫ x, (1 + ε * h x) ^ 2 ∂μ = 1 + ε ^ 2 * ∫ x, h x ^ 2 ∂μ := by
    have e : (fun x => (1 + ε * h x) ^ 2) = fun x => 1 + (2 * ε) * h x + ε ^ 2 * h x ^ 2 := by
      funext x; ring
    have j1 : Integrable (fun x => (2 * ε) * h x) μ := (hh.const_mul (2 * ε)).integrable μ
    have j2 : Integrable (fun x => ε ^ 2 * h x ^ 2) μ := (h2.const_mul (ε ^ 2)).integrable μ
    have j01 : Integrable (fun x => 1 + (2 * ε) * h x) μ := (integrable_const 1).add j1
    rw [e, integral_add j01 j2, integral_add (integrable_const 1) j1, integral_const_mul,
      integral_const_mul, hmean]
    simp
  have hm : 0 ≤ ∫ x, h x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hδ : 0 ≤ ε ^ 2 * ∫ x, h x ^ 2 ∂μ := mul_nonneg (sq_nonneg _) hm
  have e5 : (1 + ε ^ 2 * ∫ x, h x ^ 2 ∂μ) * Real.log (1 + ε ^ 2 * ∫ x, h x ^ 2 ∂μ) ≤
      (1 + ε ^ 2 * ∫ x, h x ^ 2 ∂μ) * (ε ^ 2 * ∫ x, h x ^ 2 ∂μ) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ε ^ 2 * ∫ x, h x ^ 2 ∂μ)
    linarith
  unfold Ent
  rw [e4]
  nlinarith

/-- Linearization: if `Ent((1 + ε h)²) ≤ ε² A` for all small `ε`, then `2 ∫ h² ≤ A`. -/
theorem two_mul_integral_sq_le {μ : Measure X} [IsProbabilityMeasure μ] {h : X → ℝ} (hh : BM h)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |h x| ≤ C) (hmean : ∫ x, h x ∂μ = 0) {A : ℝ}
    (hA : ∀ ε : ℝ, 0 < ε → ε * C ≤ 1 / 2 → Ent μ (fun x => (1 + ε * h x) ^ 2) ≤ ε ^ 2 * A) :
    2 * ∫ x, h x ^ 2 ∂μ ≤ A := by
  have hm : 0 ≤ ∫ x, h x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  set m := ∫ x, h x ^ 2 ∂μ with hmdef
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hK : 0 < 10 * C ^ 3 + m ^ 2 + 1 := by positivity
  set ε := min 1 (min (1 / (2 * (C + 1))) (η / (10 * C ^ 3 + m ^ 2 + 1))) with hεdef
  have hε0 : 0 < ε := by
    rw [hεdef]
    refine lt_min one_pos (lt_min (by positivity) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ 1 / (2 * (C + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ η / (10 * C ^ 3 + m ^ 2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hεC : ε * C ≤ 1 / 2 := by
    have h1 : ε * C ≤ 1 / (2 * (C + 1)) * C := mul_le_mul_of_nonneg_right hε2 hC0
    have h2 : 1 / (2 * (C + 1)) * C ≤ 1 / 2 := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
    exact h1.trans h2
  have h1 := hA ε hε0 hεC
  have h2 := ent_lin_ge hh hC hmean hε0 hεC
  rw [← hmdef] at h2
  have h3 : ε * (10 * C ^ 3 + m ^ 2 + 1) ≤ η := by
    rw [le_div_iff₀ hK] at hε3
    exact hε3
  have hε2pos : 0 < ε ^ 2 := by positivity
  -- divide by ε²
  have h4 : ε ^ 2 * (2 * m) ≤ ε ^ 2 * (A + η) := by
    have hC3 : 0 ≤ C ^ 3 := by positivity
    have hm2 : 0 ≤ m ^ 2 := sq_nonneg _
    have h5 : 10 * ε ^ 3 * C ^ 3 + ε ^ 4 * m ^ 2 ≤ ε ^ 2 * η := by
      have h6 : ε ^ 4 * m ^ 2 ≤ ε ^ 3 * m ^ 2 := by
        have : ε ^ 4 ≤ ε ^ 3 := by
          have e : ε ^ 4 = ε ^ 3 * ε := by ring
          rw [e]
          exact mul_le_of_le_one_right (by positivity) hε1
        exact mul_le_mul_of_nonneg_right this hm2
      have h7 : ε ^ 2 * (ε * (10 * C ^ 3 + m ^ 2 + 1)) ≤ ε ^ 2 * η :=
        mul_le_mul_of_nonneg_left h3 hε2pos.le
      have h8 : 0 ≤ ε ^ 3 := by positivity
      nlinarith
    nlinarith
  exact le_of_mul_le_mul_left h4 hε2pos

end Linearization

end

section

variable {d : ℕ}

/-! ### The Gaussian base measure -/

theorem integrable_exp_neg_sq (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Point d => Real.exp (-b * ‖x‖ ^ 2)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  positivity

theorem exp_neg_baseB (d : ℕ) :
    (fun x : Point d => Real.exp (-baseB d x)) = fun x => Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) := by
  funext x
  unfold baseB
  rw [neg_mul]

theorem partition_baseB (d : ℕ) :
    partition (baseB d) =
      ENNReal.ofReal ((Real.pi / (3 / 4)) ^ ((Module.finrank ℝ (Point d) : ℝ) / 2)) := by
  have hI : Integrable (fun x : Point d => Real.exp (-baseB d x)) := by
    rw [exp_neg_baseB]
    exact integrable_exp_neg_sq d (by norm_num)
  have h : ENNReal.ofReal (∫ x : Point d, Real.exp (-baseB d x)) = partition (baseB d) := by
    rw [ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    rfl
  rw [← h, exp_neg_baseB, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]

theorem gamma0_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (gamma0 d) := by
  have hpos : (0 : ℝ) < (Real.pi / (3 / 4)) ^ ((Module.finrank ℝ (Point d) : ℝ) / 2) := by
    positivity
  have h0 : partition (baseB d) ≠ 0 := by
    rw [partition_baseB]
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have htop : partition (baseB d) ≠ ⊤ := by
    rw [partition_baseB]
    exact ENNReal.ofReal_ne_top
  constructor
  unfold gamma0 gibbs
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 htop

theorem integral_gamma0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Point d → E) :
    ∫ x, F x ∂(gamma0 d) = ((partition (baseB d))⁻¹).toReal •
      ∫ x : Point d, Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) • F x := by
  have hmeas : Measurable (gibbsDensity (baseB d)) := by
    unfold gibbsDensity baseB
    fun_prop
  unfold gamma0 gibbs
  rw [integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show (ENNReal.ofReal (Real.exp (-baseB d x))).toReal • F x = _
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  unfold baseB
  simp only [neg_mul]

/-- An exponential moment of `γ₀`. -/
theorem gamma0_exp_moment (d : ℕ) :
    ∫ x, Real.exp (3 / 8 * ‖x‖ ^ 2) ∂(gamma0 d) = (2 : ℝ) ^ ((d : ℝ) / 2) := by
  rw [integral_gamma0]
  have e : (fun x : Point d => Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) • Real.exp (3 / 8 * ‖x‖ ^ 2)) =
      fun x => Real.exp (-(3 / 8 : ℝ) * ‖x‖ ^ 2) := by
    funext x
    rw [smul_eq_mul, ← Real.exp_add]
    congr 1
    ring
  have hfin : Module.finrank ℝ (Point d) = d := finrank_euclideanSpace_fin
  rw [e, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num), partition_baseB,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), hfin, smul_eq_mul]
  have h : Real.pi / (3 / 8) = 2 * (Real.pi / (3 / 4)) := by ring
  rw [h, Real.mul_rpow (by norm_num) (by positivity)]
  have hpos : (0 : ℝ) < (Real.pi / (3 / 4)) ^ ((d : ℝ) / 2) := by positivity
  field_simp

/-- Gaussian concentration: `γ₀(‖x‖ ≥ R) ≤ 1/2` once `R² ≥ 4 d`. -/
theorem gamma0_compl_ball_le {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : 4 * (d : ℝ) ≤ R ^ 2) :
    (gamma0 d).real {x : Point d | R ≤ ‖x‖} ≤ 1 / 2 := by
  have hP := gamma0_isProbabilityMeasure d
  have hmom := gamma0_exp_moment d
  have hint : Integrable (fun x : Point d => Real.exp (3 / 8 * ‖x‖ ^ 2)) (gamma0 d) := by
    apply Integrable.of_integral_ne_zero
    rw [hmom]
    positivity
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := gamma0 d)
    (Filter.Eventually.of_forall fun x : Point d => (Real.exp_pos (3 / 8 * ‖x‖ ^ 2)).le) hint
    (Real.exp (3 / 8 * R ^ 2))
  have hsub : {x : Point d | R ≤ ‖x‖} ⊆
      {x : Point d | Real.exp (3 / 8 * R ^ 2) ≤ Real.exp (3 / 8 * ‖x‖ ^ 2)} := by
    intro x hx
    have hx' : R ≤ ‖x‖ := hx
    show Real.exp (3 / 8 * R ^ 2) ≤ Real.exp (3 / 8 * ‖x‖ ^ 2)
    apply Real.exp_le_exp.mpr
    nlinarith
  have hmono : (gamma0 d).real {x : Point d | R ≤ ‖x‖} ≤
      (gamma0 d).real {x : Point d | Real.exp (3 / 8 * R ^ 2) ≤ Real.exp (3 / 8 * ‖x‖ ^ 2)} :=
    measureReal_mono hsub
  rw [hmom] at hmk
  have h2 : (2 : ℝ) ^ ((d : ℝ) / 2) ≤ Real.exp ((d : ℝ) / 2) := by
    rw [← Real.exp_one_rpow]
    exact Real.rpow_le_rpow (by norm_num) (by linarith [Real.add_one_le_exp 1]) (by positivity)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : Real.exp ((d : ℝ) / 2) * 2 ≤ Real.exp (3 / 8 * R ^ 2) := by
    have h4 : Real.exp ((d : ℝ) / 2 + 1) ≤ Real.exp (3 / 8 * R ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [Real.exp_add] at h4
    nlinarith [Real.add_one_le_exp 1, Real.exp_pos ((d : ℝ) / 2)]
  have hpos := Real.exp_pos (3 / 8 * R ^ 2)
  have h5 : Real.exp (3 / 8 * R ^ 2) * (gamma0 d).real {x : Point d | R ≤ ‖x‖} ≤
      Real.exp (3 / 8 * R ^ 2) * (1 / 2) := by
    have h6 := mul_le_mul_of_nonneg_left hmono hpos.le
    linarith
  exact le_of_mul_le_mul_left h5 hpos

theorem gamma0_ball_ge {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR0 : 0 ≤ R) (hR : 4 * (d : ℝ) ≤ R ^ 2) :
    1 / 2 ≤ (gamma0 d).real (Metric.ball (0 : Point d) R) := by
  have hP := gamma0_isProbabilityMeasure d
  have h := gamma0_compl_ball_le hd hR0 hR
  have e : {x : Point d | R ≤ ‖x‖} = (Metric.ball (0 : Point d) R)ᶜ := by
    ext x
    simp
  rw [e] at h
  have h2 := measureReal_add_measureReal_compl (μ := gamma0 d)
    (Metric.isOpen_ball (x := (0 : Point d)) (ε := R)).measurableSet
  rw [probReal_univ] at h2
  linarith

/-! ### The target `π_u` -/

variable (ϱ χ : ℝ → ℝ)

theorem capBump_eq_zero (hχ : IsRadialCutoff χ) (t : ℝ) (u : Point d) {x : Point d}
    (hx : 6 / 5 ≤ ‖x‖ / Real.sqrt d) : capBump ϱ χ d t u x = 0 := by
  unfold capBump
  have h : χ (‖x‖ / Real.sqrt d) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h2 := (hχ.support hmem).2
    linarith
  rw [h, zero_mul]

theorem integrable_exp_capBump {t : ℝ} {u : Point d} (hZ : 1 ≤ capZ ϱ χ d t u) :
    Integrable (fun x => Real.exp (capBump ϱ χ d t u x)) (gamma0 d) := by
  apply Integrable.of_integral_ne_zero
  show capZ ϱ χ d t u ≠ 0
  exact (lt_of_lt_of_le one_pos hZ).ne'

theorem capPi_isProbabilityMeasure {t : ℝ} {u : Point d} (hZ : 1 ≤ capZ ϱ χ d t u) :
    IsProbabilityMeasure (capPi ϱ χ d t u) := by
  have hZ0 : 0 < capZ ϱ χ d t u := lt_of_lt_of_le one_pos hZ
  have hint := integrable_exp_capBump ϱ χ hZ
  constructor
  unfold capPi
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (Filter.Eventually.of_forall fun x => by positivity),
    integral_div]
  show ENNReal.ofReal (capZ ϱ χ d t u / capZ ϱ χ d t u) = 1
  rw [div_self hZ0.ne', ENNReal.ofReal_one]

/-- `γ₀ ≤ 3.1 π_u`. -/
theorem gamma0_le_capPi {t : ℝ} {u : Point d}
    (hden : gamma0 d = (capPi ϱ χ d t u).withDensity
      (fun x => ENNReal.ofReal (capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x))))
    (hle : ∀ x, capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x) ≤ 3.1) {S : Set (Point d)}
    (hS : MeasurableSet S) :
    gamma0 d S ≤ ENNReal.ofReal 3.1 * capPi ϱ χ d t u S := by
  calc gamma0 d S = ((capPi ϱ χ d t u).withDensity
        (fun x => ENNReal.ofReal (capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x)))) S := by
        rw [← hden]
    _ = ∫⁻ x in S, ENNReal.ofReal (capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x))
          ∂(capPi ϱ χ d t u) := withDensity_apply _ hS
    _ ≤ ∫⁻ _ in S, ENNReal.ofReal 3.1 ∂(capPi ϱ χ d t u) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hle x)
    _ = ENNReal.ofReal 3.1 * capPi ϱ χ d t u S := setLIntegral_const _ _

/-- A ball of radius `R ≥ 2 √d` carries a fixed fraction of the mass of `π_u`. -/
theorem capPi_ball_ge {d : ℕ} (hd : 1 ≤ d) {t : ℝ} {u : Point d} (hZ : 1 ≤ capZ ϱ χ d t u)
    (hden : gamma0 d = (capPi ϱ χ d t u).withDensity
      (fun x => ENNReal.ofReal (capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x))))
    (hle : ∀ x, capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x) ≤ 3.1) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : 4 * (d : ℝ) ≤ R ^ 2) :
    5 / 31 ≤ (capPi ϱ χ d t u).real (Metric.ball (0 : Point d) R) := by
  have hP := capPi_isProbabilityMeasure ϱ χ hZ
  have hP0 := gamma0_isProbabilityMeasure d
  have h1 := gamma0_ball_ge hd hR0 hR
  have h2 := gamma0_le_capPi ϱ χ hden hle
    (Metric.isOpen_ball (x := (0 : Point d)) (ε := R)).measurableSet
  have h3 : (gamma0 d).real (Metric.ball (0 : Point d) R) ≤
      3.1 * (capPi ϱ χ d t u).real (Metric.ball (0 : Point d) R) := by
    have h4 := ENNReal.toReal_mono (by finiteness) h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h4
  norm_num at h3 ⊢
  linarith

/-- Integration against `π_u` in terms of Lebesgue measure. -/
theorem integral_capPi {t : ℝ} {u : Point d} (hm : Measurable (capBump ϱ χ d t u))
    (hZ : 0 < capZ ϱ χ d t u) (F : Point d → ℝ) :
    ∫ x, F x ∂(capPi ϱ χ d t u) =
      ((partition (baseB d))⁻¹).toReal * ((capZ ϱ χ d t u)⁻¹ *
        ∫ x : Point d, Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) *
          (Real.exp (capBump ϱ χ d t u x) * F x)) := by
  have h0 := integral_withDensity_eq_integral_toReal_smul (μ := gamma0 d)
    (f := fun x => ENNReal.ofReal (Real.exp (capBump ϱ χ d t u x) / capZ ϱ χ d t u))
    (hm.exp.div_const _).ennreal_ofReal (ae_of_all _ fun x => ENNReal.ofReal_lt_top) F
  unfold capPi
  rw [h0, integral_gamma0 (E := ℝ), smul_eq_mul]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) •
      ((ENNReal.ofReal (Real.exp (capBump ϱ χ d t u x) / capZ ϱ χ d t u)).toReal • F x) = _
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, smul_eq_mul]
  field_simp

/-! ### The bump `b_u(x) = χ(‖x‖/√d) h_t(s_u(x))` -/

theorem lat_smul (u x : Point d) {c : ℝ} (hc : 0 < c) : lat d u (c • x) = lat d u x := by
  unfold lat
  by_cases hx : x = 0
  · simp [hx]
  · have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
    rw [if_neg hcx, if_neg hx, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp

theorem capBump_smul (t : ℝ) (u x : Point d) {c : ℝ} (hc : 0 < c) :
    capBump ϱ χ d t u (c • x) = χ (c * (‖x‖ / Real.sqrt d)) * hinge ϱ t (lat d u x) := by
  unfold capBump
  rw [lat_smul u x hc, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_div_assoc]

theorem contDiff_baseB (d : ℕ) : ContDiff ℝ ∞ (baseB d) := by
  unfold baseB
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

theorem contDiff_capBump {t : ℝ} {u : Point d} (hV : ContDiff ℝ ∞ (capV ϱ χ d t u)) :
    ContDiff ℝ ∞ (capBump ϱ χ d t u) := by
  have e : capBump ϱ χ d t u = fun x => baseB d x - capV ϱ χ d t u x := by
    funext x
    unfold capV
    ring
  rw [e]
  exact (contDiff_baseB d).sub hV

theorem capBump_bounds (hχ : IsRadialCutoff χ) {t : ℝ}
    (hh : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2) (u x : Point d) :
    0 ≤ capBump ϱ χ d t u x ∧ capBump ϱ χ d t u x ≤ 4 * t ^ 2 := by
  unfold capBump
  have h1 := hχ.range (‖x‖ / Real.sqrt d)
  have h2 := hh (lat d u x)
  constructor
  · exact mul_nonneg h1.1 h2.1
  · calc χ (‖x‖ / Real.sqrt d) * hinge ϱ t (lat d u x) ≤ 1 * (4 * t ^ 2) :=
          mul_le_mul h1.2 h2.2 h2.1 zero_le_one
      _ = 4 * t ^ 2 := one_mul _

theorem hasCompactSupport_capBump (hχ : IsRadialCutoff χ) {d : ℕ} (hd : 1 ≤ d) (t : ℝ)
    (u : Point d) : HasCompactSupport (capBump ϱ χ d t u) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd'
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Point d) (6 / 5 * Real.sqrt d))
    fun x hx => ?_
  apply capBump_eq_zero ϱ χ hχ t u
  rw [mem_closedBall_zero_iff, not_le] at hx
  rw [le_div_iff₀ hsd]
  exact hx.le

/-- A bound for the derivative of a smooth function with compact support. -/
theorem exists_fderiv_bound {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ G := by
  obtain ⟨G, hG⟩ :=
    (hf.continuous_fderiv (by simp)).bounded_above_of_compact_support (hc.fderiv ℝ)
  exact ⟨G, (norm_nonneg _).trans (hG 0), hG⟩

/-- The derivative of the cutoff is bounded and vanishes on `[6/5, ∞)`. -/
theorem exists_deriv_cutoff_bound (hχ : IsRadialCutoff χ) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ r, |deriv χ r| ≤ K) ∧ ∀ r, 6 / 5 ≤ r → deriv χ r = 0 := by
  have hc : Continuous (deriv χ) := hχ.smooth.continuous_deriv (by simp)
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 6 / 5)).exists_bound_of_continuousOn hc.continuousOn
  have hzero : ∀ r, r ∉ Set.Ioo (1 / 2 : ℝ) (6 / 5) → deriv χ r = 0 := by
    intro r hr
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact hr (hχ.support (tsupport_deriv_subset hmem))
  refine ⟨max K 0, le_max_right _ _, fun r => ?_, fun r hr => hzero r fun h => ?_⟩
  · by_cases hr : r ∈ Set.Ioo (1 / 2 : ℝ) (6 / 5)
    · have h := hK r ⟨hr.1.le, hr.2.le⟩
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
    · rw [hzero r hr, abs_zero]
      exact le_max_right _ _
  · have := h.2
    linarith

/-- The radial derivative of the bump: `x · ∇b_u(x) = (‖x‖/√d) χ'(‖x‖/√d) h_t(s_u(x))`. -/
theorem fderiv_capBump_self {t : ℝ} {u : Point d}
    (hb : Differentiable ℝ (capBump ϱ χ d t u)) (hχ : Differentiable ℝ χ) (x : Point d) :
    fderiv ℝ (capBump ϱ χ d t u) x x =
      deriv χ (‖x‖ / Real.sqrt d) * (‖x‖ / Real.sqrt d) * hinge ϱ t (lat d u x) := by
  have h1 : HasDerivAt (fun c : ℝ => c • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h2 : HasFDerivAt (capBump ϱ χ d t u) (fderiv ℝ (capBump ϱ χ d t u) x) ((1 : ℝ) • x) := by
    rw [one_smul]
    exact (hb x).hasFDerivAt
  have h3' := HasFDerivAt.comp_hasDerivAt (1 : ℝ) h2 h1
  have h3 : HasDerivAt (fun c : ℝ => capBump ϱ χ d t u (c • x))
      (fderiv ℝ (capBump ϱ χ d t u) x x) 1 := h3'
  have h5 : HasDerivAt (fun c : ℝ => c * (‖x‖ / Real.sqrt d)) (‖x‖ / Real.sqrt d) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (‖x‖ / Real.sqrt d)
  have h6 : HasDerivAt (fun c : ℝ => χ (c * (‖x‖ / Real.sqrt d)))
      (deriv χ (1 * (‖x‖ / Real.sqrt d)) * (‖x‖ / Real.sqrt d)) 1 :=
    (hχ (1 * (‖x‖ / Real.sqrt d))).hasDerivAt.comp (1 : ℝ) h5
  have h4 : HasDerivAt (fun c : ℝ => χ (c * (‖x‖ / Real.sqrt d)) * hinge ϱ t (lat d u x))
      (deriv χ (1 * (‖x‖ / Real.sqrt d)) * (‖x‖ / Real.sqrt d) * hinge ϱ t (lat d u x)) 1 :=
    h6.mul_const _
  have h7 : (fun c : ℝ => capBump ϱ χ d t u (c • x)) =ᶠ[𝓝 1]
      fun c => χ (c * (‖x‖ / Real.sqrt d)) * hinge ϱ t (lat d u x) := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with c hc
    exact capBump_smul ϱ χ t u x hc
  have h9 := h3.unique (h4.congr_of_eventuallyEq h7)
  rw [h9, one_mul]

/-- The radial derivative of the bump vanishes outside the ball of radius `2√d` and is at most
`8 K d` inside. -/
theorem fderiv_capBump_self_bounds {d : ℕ} (hd : 1 ≤ d) {t : ℝ} {u : Point d}
    (hb : Differentiable ℝ (capBump ϱ χ d t u)) (hχ : Differentiable ℝ χ)
    (hh : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ r, |deriv χ r| ≤ K) (hK' : ∀ r, 6 / 5 ≤ r → deriv χ r = 0) (ht : t ^ 2 ≤ (d : ℝ))
    (x : Point d) :
    (2 * Real.sqrt d ≤ ‖x‖ → fderiv ℝ (capBump ϱ χ d t u) x x = 0) ∧
      (‖x‖ < 2 * Real.sqrt d → |fderiv ℝ (capBump ϱ χ d t u) x x| ≤ 8 * K * d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd'
  rw [fderiv_capBump_self ϱ χ hb hχ]
  constructor
  · intro hx
    have hr : 6 / 5 ≤ ‖x‖ / Real.sqrt d := by
      rw [le_div_iff₀ hsd]
      linarith
    rw [hK' _ hr, zero_mul, zero_mul]
  · intro hx
    have hr : ‖x‖ / Real.sqrt d ≤ 2 := by
      rw [div_le_iff₀ hsd]
      linarith
    have hr0 : 0 ≤ ‖x‖ / Real.sqrt d := by positivity
    have h2 := hh (lat d u x)
    rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg h2.1]
    calc |deriv χ (‖x‖ / Real.sqrt d)| * (‖x‖ / Real.sqrt d) * hinge ϱ t (lat d u x)
        ≤ K * 2 * (4 * t ^ 2) :=
          mul_le_mul (mul_le_mul (hK _) hr hr0 hK0) h2.2 h2.1 (by positivity)
      _ = 8 * K * t ^ 2 := by ring
      _ ≤ 8 * K * d := mul_le_mul_of_nonneg_left ht (by positivity)

end

section

variable {d : ℕ}

/-! ### Integration by parts against Lebesgue measure -/

theorem integrable_of_gauss_bound {F : Point d → ℝ} (hF : Continuous F) {K c : ℝ} (hc : 0 < c)
    (hK : ∀ x, |F x| ≤ K * Real.exp (-c * ‖x‖ ^ 2)) : Integrable F := by
  refine Integrable.mono' ((integrable_exp_neg_sq d hc).const_mul K) hF.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hK x

theorem le_exp_quarter_sq (y : ℝ) : y ≤ Real.exp (1 / 4 * y ^ 2) := by
  have := Real.add_one_le_exp (1 / 4 * y ^ 2)
  nlinarith [sq_nonneg (y / 2 - 1)]

theorem mul_exp_neg_le (y : ℝ) :
    y * Real.exp (-(1 / 2 : ℝ) * y ^ 2) ≤ Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
  have h2 : Real.exp (1 / 4 * y ^ 2) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) =
      Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc y * Real.exp (-(1 / 2 : ℝ) * y ^ 2)
      ≤ Real.exp (1 / 4 * y ^ 2) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) :=
        mul_le_mul_of_nonneg_right (le_exp_quarter_sq y) (Real.exp_pos _).le
    _ = _ := h2

theorem exp_three_quarter_le (y : ℝ) :
    Real.exp (-(3 / 4 : ℝ) * y ^ 2) ≤ Real.exp (-(1 / 2 : ℝ) * y ^ 2) :=
  Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])

theorem mul_exp_three_quarter_le (y : ℝ) :
    y * Real.exp (-(3 / 4 : ℝ) * y ^ 2) ≤ Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
  have h2 : Real.exp (1 / 4 * y ^ 2) * Real.exp (-(3 / 4 : ℝ) * y ^ 2) =
      Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc y * Real.exp (-(3 / 4 : ℝ) * y ^ 2)
      ≤ Real.exp (1 / 4 * y ^ 2) * Real.exp (-(3 / 4 : ℝ) * y ^ 2) :=
        mul_le_mul_of_nonneg_right (le_exp_quarter_sq y) (Real.exp_pos _).le
    _ = _ := h2

/-- One coordinate of the integration by parts: `∫ ⟪v,x⟫ ∂_v G = −∫ G` for a unit vector `v`. -/
theorem integral_inner_mul_fderiv {G : Point d → ℝ} (hG : ContDiff ℝ 1 G) {K : ℝ}
    (hK0 : ∀ x, |G x| ≤ K * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))
    (hK1 : ∀ x v, |fderiv ℝ G x v| ≤ K * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * ‖v‖)
    {v : Point d} (hv : ‖v‖ = 1) :
    Integrable (fun x => ⟪v, x⟫ * fderiv ℝ G x v) ∧
      ∫ x, ⟪v, x⟫ * fderiv ℝ G x v = -∫ x, G x := by
  have hK : 0 ≤ K := by
    have h := (abs_nonneg (G 0)).trans (hK0 0)
    simpa using h
  have hGd : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hGint : Integrable G := integrable_of_gauss_bound hG.continuous (by norm_num) hK0
  have hcf : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  have hfd : ∀ x, fderiv ℝ (fun y : Point d => ⟪v, y⟫) x = innerSL ℝ v := fun x =>
    (innerSL ℝ v).hasFDerivAt.fderiv
  have b1 : ∀ x, |⟪v, x⟫| ≤ ‖x‖ := fun x => by
    have h := abs_real_inner_le_norm v x
    rwa [hv, one_mul] at h
  have hone : ∀ x, fderiv ℝ (fun y : Point d => ⟪v, y⟫) x v * G x = G x := fun x => by
    rw [hfd, innerSL_apply_apply, real_inner_self_eq_norm_sq, hv]
    ring
  have i1 : Integrable (fun x => ⟪v, x⟫ * fderiv ℝ G x v) := by
    refine integrable_of_gauss_bound (K := K) (c := 1 / 4) ?_ (by norm_num) fun x => ?_
    · exact (continuous_const.inner continuous_id).mul (hcf.clm_apply continuous_const)
    · rw [abs_mul]
      have h2 : |fderiv ℝ G x v| ≤ K * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by
        have h := hK1 x v
        rwa [hv, mul_one] at h
      calc |⟪v, x⟫| * |fderiv ℝ G x v| ≤ ‖x‖ * (K * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) :=
            mul_le_mul (b1 x) h2 (abs_nonneg _) (norm_nonneg _)
        _ = K * (‖x‖ * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) := by ring
        _ ≤ K * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_exp_neg_le ‖x‖) hK
  have i2 : Integrable (fun x => ⟪v, x⟫ * G x) := by
    refine integrable_of_gauss_bound (K := K) (c := 1 / 4) ?_ (by norm_num) fun x => ?_
    · exact (continuous_const.inner continuous_id).mul hG.continuous
    · rw [abs_mul]
      calc |⟪v, x⟫| * |G x| ≤ ‖x‖ * (K * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) :=
            mul_le_mul (b1 x) (hK0 x) (abs_nonneg _) (norm_nonneg _)
        _ = K * (‖x‖ * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) := by ring
        _ ≤ K * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_exp_neg_le ‖x‖) hK
  have i3 : Integrable (fun x => fderiv ℝ (fun y : Point d => ⟪v, y⟫) x v * G x) := by
    have e : (fun x => fderiv ℝ (fun y : Point d => ⟪v, y⟫) x v * G x) = G := funext hone
    rw [e]
    exact hGint
  refine ⟨i1, ?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Point d))) (f := fun y : Point d => ⟪v, y⟫) (g := G) (v := v)
    i3 i1 i2 (fun x _ => (innerSL ℝ v).differentiableAt) (fun x _ => hGd x)
  rw [h]
  congr 1
  exact integral_congr_ae (ae_of_all _ hone)

/-- `∫ ∇G(x)·x dx = −d ∫ G` for a `C¹` function such that `G` and `∇G` have Gaussian decay. -/
theorem integral_fderiv_self {G : Point d → ℝ} (hG : ContDiff ℝ 1 G) {K : ℝ}
    (hK0 : ∀ x, |G x| ≤ K * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))
    (hK1 : ∀ x v, |fderiv ℝ G x v| ≤ K * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * ‖v‖) :
    Integrable (fun x => fderiv ℝ G x x) ∧ ∫ x, fderiv ℝ G x x = -(d : ℝ) * ∫ x, G x := by
  have hnorm : ∀ i, ‖EuclideanSpace.basisFun (Fin d) ℝ i‖ = 1 := fun i =>
    (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i
  have key := fun i => integral_inner_mul_fderiv hG hK0 hK1 (hnorm i)
  have hsum : (fun x : Point d => fderiv ℝ G x x) = fun x =>
      ∑ i, ⟪EuclideanSpace.basisFun (Fin d) ℝ i, x⟫ *
        fderiv ℝ G x (EuclideanSpace.basisFun (Fin d) ℝ i) := by
    funext x
    have hx := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' x
    have h1 : fderiv ℝ G x x = fderiv ℝ G x
        (∑ i, ⟪EuclideanSpace.basisFun (Fin d) ℝ i, x⟫ • EuclideanSpace.basisFun (Fin d) ℝ i) :=
      (congrArg (fderiv ℝ G x) hx).symm
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [hsum]
  refine ⟨integrable_finsetSum _ fun i _ => (key i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (key i).1]
  simp_rw [fun i => (key i).2]
  simp

/-! ### The weight of `π_u` -/

variable (ϱ χ : ℝ → ℝ)

/-- The unnormalized density of `π_u` with respect to Lebesgue measure. -/
noncomputable def wt (d : ℕ) (t : ℝ) (u x : Point d) : ℝ :=
  Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) * Real.exp (capBump ϱ χ d t u x)

theorem wt_nonneg (t : ℝ) (u x : Point d) : 0 ≤ wt ϱ χ d t u x := by
  unfold wt
  positivity

theorem wt_le {t : ℝ} {u : Point d} {M : ℝ} (hM : ∀ x, capBump ϱ χ d t u x ≤ M) (x : Point d) :
    wt ϱ χ d t u x ≤ Real.exp M * Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) := by
  unfold wt
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hM x)) (Real.exp_pos _).le

theorem contDiff_wt {t : ℝ} {u : Point d} (hb : ContDiff ℝ ∞ (capBump ϱ χ d t u)) :
    ContDiff ℝ ∞ (wt ϱ χ d t u) := by
  unfold wt
  exact (contDiff_const.mul (contDiff_norm_sq ℝ)).exp.mul hb.exp

theorem hasFDerivAt_wt {t : ℝ} {u x : Point d}
    (hb : DifferentiableAt ℝ (capBump ϱ χ d t u) x) :
    HasFDerivAt (wt ϱ χ d t u)
      (wt ϱ χ d t u x • (fderiv ℝ (capBump ϱ χ d t u) x - (3 / 2 : ℝ) • innerSL ℝ x)) x := by
  have h1 : HasFDerivAt (fun y : Point d => -(3 / 4 : ℝ) * ‖y‖ ^ 2)
      (-(3 / 4 : ℝ) • (2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(3 / 4 : ℝ))
  have h2 := (h1.add hb.hasFDerivAt).exp
  have e : wt ϱ χ d t u =
      fun y => Real.exp (-(3 / 4 : ℝ) * ‖y‖ ^ 2 + capBump ϱ χ d t u y) := by
    funext y
    unfold wt
    rw [Real.exp_add]
  have e2 : wt ϱ χ d t u x = Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2 + capBump ϱ χ d t u x) :=
    congrFun e x
  rw [e2, e]
  refine h2.congr_fderiv ?_
  ext v
  simp
  ring

theorem fderiv_sq_mul_wt_apply {t : ℝ} {u x : Point d} {g : Point d → ℝ}
    (hg : DifferentiableAt ℝ g x) (hb : DifferentiableAt ℝ (capBump ϱ χ d t u) x) (v : Point d) :
    fderiv ℝ (fun y => g y ^ 2 * wt ϱ χ d t u y) x v =
      wt ϱ χ d t u x * (g x ^ 2 * (fderiv ℝ (capBump ϱ χ d t u) x v - 3 / 2 * ⟪x, v⟫) +
        2 * g x * fderiv ℝ g x v) := by
  have h1 : HasFDerivAt (fun y => g y ^ 2 * wt ϱ χ d t u y)
      (g x ^ 2 • wt ϱ χ d t u x • (fderiv ℝ (capBump ϱ χ d t u) x - (3 / 2 : ℝ) • innerSL ℝ x) +
        wt ϱ χ d t u x • (2 • g x ^ (2 - 1)) • fderiv ℝ g x) x :=
    (hg.hasFDerivAt.pow 2).mul (hasFDerivAt_wt ϱ χ hb)
  rw [h1.fderiv]
  simp
  ring

end

section

variable {d : ℕ}

theorem fderiv_eq_inner_gradient (f : Point d → ℝ) (x v : Point d) :
    fderiv ℝ f x v = ⟪gradient f x, v⟫ := by
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]

theorem continuous_gradient {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (gradient f) := by
  have e : gradient f = fun x => (InnerProductSpace.toDual ℝ (Point d)).symm (fderiv ℝ f x) := rfl
  rw [e]
  exact (InnerProductSpace.toDual ℝ (Point d)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

variable (ϱ χ : ℝ → ℝ)

/-! ### Bounds for `G = g² w` -/

theorem sq_mul_wt_bound {t : ℝ} {u : Point d} {M : ℝ} (hM : ∀ x, capBump ϱ χ d t u x ≤ M)
    {g : Point d → ℝ} {C : ℝ} (hC : ∀ x, |g x| ≤ C) {L : ℝ} (hL : C ^ 2 ≤ L) (x : Point d) :
    |g x ^ 2 * wt ϱ χ d t u x| ≤ Real.exp M * L * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  have hw := wt_le ϱ χ hM x
  have hw0 := wt_nonneg ϱ χ t u x
  have h4 : g x ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  have e1 := exp_three_quarter_le ‖x‖
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hw0)]
  calc g x ^ 2 * wt ϱ χ d t u x
      ≤ L * (Real.exp M * Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2)) :=
        mul_le_mul (h4.trans hL) hw hw0 ((sq_nonneg _).trans hL)
    _ ≤ L * (Real.exp M * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 (Real.exp_pos _).le)
          ((sq_nonneg _).trans hL)
    _ = _ := by ring

theorem fderiv_sq_mul_wt_bound {t : ℝ} {u : Point d} {M : ℝ}
    (hM : ∀ x, capBump ϱ χ d t u x ≤ M) (hb : Differentiable ℝ (capBump ϱ χ d t u)) {Gb : ℝ}
    (hGb0 : 0 ≤ Gb) (hGb : ∀ x, ‖fderiv ℝ (capBump ϱ χ d t u) x‖ ≤ Gb) {g : Point d → ℝ}
    (hg : Differentiable ℝ g) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |g x| ≤ C) {G₁ : ℝ}
    (hG0 : 0 ≤ G₁) (hG₁ : ∀ x, ‖gradient g x‖ ≤ G₁) {L : ℝ}
    (hL : C ^ 2 * Gb + 2 * C * G₁ + 3 / 2 * C ^ 2 ≤ L) (x v : Point d) :
    |fderiv ℝ (fun y => g y ^ 2 * wt ϱ χ d t u y) x v| ≤
      Real.exp M * L * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * ‖v‖ := by
  rw [fderiv_sq_mul_wt_apply ϱ χ (hg x) (hb x) v, abs_mul, abs_of_nonneg (wt_nonneg ϱ χ t u x)]
  have hw := wt_le ϱ χ hM x
  have hw0 := wt_nonneg ϱ χ t u x
  have hn := norm_nonneg x
  have hv := norm_nonneg v
  have h1 : |fderiv ℝ (capBump ϱ χ d t u) x v| ≤ Gb * ‖v‖ := by
    have h := (fderiv ℝ (capBump ϱ χ d t u) x).le_opNorm v
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hGb x) hv)
  have h2 : |⟪x, v⟫| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
  have h3 : |fderiv ℝ g x v| ≤ G₁ * ‖v‖ := by
    rw [fderiv_eq_inner_gradient]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hG₁ x) hv)
  have h4 : g x ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  have a1 : |g x ^ 2 * (fderiv ℝ (capBump ϱ χ d t u) x v - 3 / 2 * ⟪x, v⟫)| ≤
      C ^ 2 * (Gb * ‖v‖ + 3 / 2 * (‖x‖ * ‖v‖)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have a2 : |fderiv ℝ (capBump ϱ χ d t u) x v - 3 / 2 * ⟪x, v⟫| ≤
        Gb * ‖v‖ + 3 / 2 * (‖x‖ * ‖v‖) := by
      have h := abs_sub (fderiv ℝ (capBump ϱ χ d t u) x v) (3 / 2 * ⟪x, v⟫)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at h
      linarith
    exact mul_le_mul h4 a2 (abs_nonneg _) (sq_nonneg _)
  have a3 : |2 * g x * fderiv ℝ g x v| ≤ 2 * C * (G₁ * ‖v‖) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hC x) (by norm_num)) h3 (abs_nonneg _)
      (by positivity)
  have a4 : |g x ^ 2 * (fderiv ℝ (capBump ϱ χ d t u) x v - 3 / 2 * ⟪x, v⟫) +
      2 * g x * fderiv ℝ g x v| ≤ (C ^ 2 * Gb + 2 * C * G₁ + 3 / 2 * C ^ 2 * ‖x‖) * ‖v‖ := by
    calc _ ≤ C ^ 2 * (Gb * ‖v‖ + 3 / 2 * (‖x‖ * ‖v‖)) + 2 * C * (G₁ * ‖v‖) :=
          (abs_add_le _ _).trans (add_le_add a1 a3)
      _ = _ := by ring
  have e1 := exp_three_quarter_le ‖x‖
  have e2 := mul_exp_three_quarter_le ‖x‖
  have ha : 0 ≤ C ^ 2 * Gb + 2 * C * G₁ := by positivity
  have hc : 0 ≤ 3 / 2 * C ^ 2 := by positivity
  have hE := (Real.exp_pos (-(1 / 2 : ℝ) * ‖x‖ ^ 2)).le
  have a5 : wt ϱ χ d t u x * (C ^ 2 * Gb + 2 * C * G₁ + 3 / 2 * C ^ 2 * ‖x‖) ≤
      Real.exp M * L * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    calc wt ϱ χ d t u x * (C ^ 2 * Gb + 2 * C * G₁ + 3 / 2 * C ^ 2 * ‖x‖)
        ≤ Real.exp M * Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) *
            (C ^ 2 * Gb + 2 * C * G₁ + 3 / 2 * C ^ 2 * ‖x‖) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
      _ = Real.exp M * ((C ^ 2 * Gb + 2 * C * G₁) * Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) +
            3 / 2 * C ^ 2 * (‖x‖ * Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2))) := by ring
      _ ≤ Real.exp M * ((C ^ 2 * Gb + 2 * C * G₁) * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) +
            3 / 2 * C ^ 2 * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left e1 ha)
            (mul_le_mul_of_nonneg_left e2 hc)) (Real.exp_pos _).le
      _ = Real.exp M * (C ^ 2 * Gb + 2 * C * G₁ + 3 / 2 * C ^ 2) *
            Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by ring
      _ ≤ Real.exp M * L * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (Real.exp_pos _).le) hE
  calc wt ϱ χ d t u x * |g x ^ 2 * (fderiv ℝ (capBump ϱ χ d t u) x v - 3 / 2 * ⟪x, v⟫) +
        2 * g x * fderiv ℝ g x v|
      ≤ wt ϱ χ d t u x * ((C ^ 2 * Gb + 2 * C * G₁ + 3 / 2 * C ^ 2 * ‖x‖) * ‖v‖) :=
        mul_le_mul_of_nonneg_left a4 hw0
    _ = wt ϱ χ d t u x * (C ^ 2 * Gb + 2 * C * G₁ + 3 / 2 * C ^ 2 * ‖x‖) * ‖v‖ := by ring
    _ ≤ Real.exp M * L * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * ‖v‖ :=
        mul_le_mul_of_nonneg_right a5 hv

/-! ### The Lyapunov estimate -/

/-- `P = 2 g (x·∇g) + g² (x·∇b − (3/2)‖x‖² + d)`; the divergence of `x g² w` is `w P`. -/
noncomputable def lyapP (g b : Point d → ℝ) (x : Point d) : ℝ :=
  2 * g x * fderiv ℝ g x x + g x ^ 2 * (fderiv ℝ b x x - 3 / 2 * ‖x‖ ^ 2 + d)

/-- `Q = 4‖∇g‖² + (8K + 1) d g² 1_B − 4 d g² 1_{Bᶜ}` with `B` the ball of radius `2√d`. -/
noncomputable def lyapQ (g : Point d → ℝ) (K : ℝ) (x : Point d) : ℝ :=
  4 * ‖gradient g x‖ ^ 2 +
    (Metric.ball (0 : Point d) (2 * Real.sqrt d)).indicator
      (fun x => (8 * K + 1) * d * g x ^ 2) x -
    (Metric.ball (0 : Point d) (2 * Real.sqrt d))ᶜ.indicator (fun x => 4 * d * g x ^ 2) x

theorem two_mul_le {gx gp A n : ℝ} (hgp : |gp| ≤ A * n) :
    2 * gx * gp ≤ 4 * A ^ 2 + gx ^ 2 * n ^ 2 / 4 := by
  have h1 : gx * gp ≤ |gx| * (A * n) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hgp (abs_nonneg _))
  have h2 : 0 ≤ 4 * A ^ 2 - 2 * (|gx| * (A * n)) + |gx| ^ 2 * n ^ 2 / 4 := by
    nlinarith [sq_nonneg (2 * A - |gx| * n / 2)]
  rw [sq_abs] at h2
  linarith

theorem lyapP_le_lyapQ {d : ℕ} (hd : 1 ≤ d) {g b : Point d → ℝ} {K : ℝ}
    (hb : ∀ x : Point d, (2 * Real.sqrt d ≤ ‖x‖ → fderiv ℝ b x x = 0) ∧
      (‖x‖ < 2 * Real.sqrt d → |fderiv ℝ b x x| ≤ 8 * K * d)) (x : Point d) :
    lyapP g b x ≤ lyapQ g K x := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hgp : |fderiv ℝ g x x| ≤ ‖gradient g x‖ * ‖x‖ := by
    rw [fderiv_eq_inner_gradient]
    exact abs_real_inner_le_norm _ _
  have h1 := two_mul_le (gx := g x) hgp
  have hg2 : 0 ≤ g x ^ 2 := sq_nonneg _
  have hgn : 0 ≤ g x ^ 2 * ‖x‖ ^ 2 := by positivity
  unfold lyapP lyapQ
  by_cases hx : x ∈ Metric.ball (0 : Point d) (2 * Real.sqrt d)
  · have hx' : ‖x‖ < 2 * Real.sqrt d := mem_ball_zero_iff.mp hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
    have h2 := (abs_le.mp ((hb x).2 hx')).2
    have h3 : g x ^ 2 * fderiv ℝ b x x ≤ g x ^ 2 * (8 * K * d) :=
      mul_le_mul_of_nonneg_left h2 hg2
    nlinarith
  · have hx' : 2 * Real.sqrt d ≤ ‖x‖ := by
      rw [mem_ball_zero_iff] at hx
      exact not_lt.mp hx
    rw [Set.indicator_of_notMem hx, Set.indicator_of_mem (show x ∈ (Metric.ball (0 : Point d)
      (2 * Real.sqrt d))ᶜ from hx), (hb x).1 hx']
    have hsq : 4 * (d : ℝ) ≤ ‖x‖ ^ 2 := by
      have h4 : (2 * Real.sqrt d) ^ 2 ≤ ‖x‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hx' 2
      rw [mul_pow, Real.sq_sqrt (by linarith)] at h4
      linarith
    have h5 : g x ^ 2 * (4 * d) ≤ g x ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hg2
    nlinarith

theorem abs_lyapQ_le {g : Point d → ℝ} {K : ℝ} (hK0 : 0 ≤ K) {C : ℝ} (hC : ∀ x, |g x| ≤ C)
    {G₁ : ℝ} (hG₁ : ∀ x, ‖gradient g x‖ ≤ G₁) (x : Point d) :
    |lyapQ g K x| ≤ 4 * G₁ ^ 2 + (8 * K + 1) * d * C ^ 2 + 4 * d * C ^ 2 := by
  have h4 : g x ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  have h5 : ‖gradient g x‖ ^ 2 ≤ G₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hG₁ x) 2
  have hg2 : 0 ≤ g x ^ 2 := sq_nonneg _
  have hn : 0 ≤ ‖gradient g x‖ ^ 2 := sq_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h6 : (8 * K + 1) * d * g x ^ 2 ≤ (8 * K + 1) * d * C ^ 2 :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have h7 : 4 * d * g x ^ 2 ≤ 4 * d * C ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
  have h8 : 0 ≤ (8 * K + 1) * d * g x ^ 2 := by positivity
  have h9 : 0 ≤ 4 * d * g x ^ 2 := by positivity
  unfold lyapQ
  rw [abs_le]
  by_cases hx : x ∈ Metric.ball (0 : Point d) (2 * Real.sqrt d)
  · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
    constructor <;> nlinarith
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem (show x ∈ (Metric.ball (0 : Point d)
      (2 * Real.sqrt d))ᶜ from hx)]
    constructor <;> nlinarith

theorem measurable_lyapQ {g : Point d → ℝ} (hg : ContDiff ℝ ∞ g) (K : ℝ) :
    Measurable (lyapQ g K) := by
  have hBm : MeasurableSet (Metric.ball (0 : Point d) (2 * Real.sqrt d)) :=
    Metric.isOpen_ball.measurableSet
  have h1 : Measurable (fun x => 4 * ‖gradient g x‖ ^ 2) :=
    (continuous_const.mul ((continuous_gradient (hg.of_le (by simp))).norm.pow 2)).measurable
  have h2 : Measurable (fun x : Point d => (8 * K + 1) * d * g x ^ 2) :=
    (continuous_const.mul (hg.continuous.pow 2)).measurable
  have h3 : Measurable (fun x : Point d => 4 * (d : ℝ) * g x ^ 2) :=
    (continuous_const.mul (hg.continuous.pow 2)).measurable
  unfold lyapQ
  exact (h1.add (h2.indicator hBm)).sub (h3.indicator hBm.compl)

/-- The integral of `Q` against a finite measure. -/
theorem integral_lyapQ (π : Measure (Point d)) [IsFiniteMeasure π] {g : Point d → ℝ}
    (hg : ContDiff ℝ ∞ g) (K : ℝ) {C : ℝ} (hC : ∀ x, |g x| ≤ C) {G₁ : ℝ}
    (hG₁ : ∀ x, ‖gradient g x‖ ≤ G₁) :
    ∫ x, lyapQ g K x ∂π = 4 * energy π g +
      (8 * K + 1) * d * ∫ x in Metric.ball (0 : Point d) (2 * Real.sqrt d), g x ^ 2 ∂π -
      4 * d * ∫ x in (Metric.ball (0 : Point d) (2 * Real.sqrt d))ᶜ, g x ^ 2 ∂π := by
  have hBm : MeasurableSet (Metric.ball (0 : Point d) (2 * Real.sqrt d)) :=
    Metric.isOpen_ball.measurableSet
  have b1 : BM (fun x => ‖gradient g x‖ ^ 2) :=
    ⟨((continuous_gradient (hg.of_le (by simp))).norm.pow 2).measurable, G₁ ^ 2, fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hG₁ x) 2⟩
  have b2 : BM (fun x => g x ^ 2) := BM.sq ⟨hg.continuous.measurable, C, hC⟩
  have i1 : Integrable (fun x => 4 * ‖gradient g x‖ ^ 2) π := (b1.const_mul 4).integrable π
  have i2 : Integrable ((Metric.ball (0 : Point d) (2 * Real.sqrt d)).indicator
      (fun x => (8 * K + 1) * d * g x ^ 2)) π :=
    ((b2.const_mul _).indicator hBm).integrable π
  have i3 : Integrable ((Metric.ball (0 : Point d) (2 * Real.sqrt d))ᶜ.indicator
      (fun x => 4 * d * g x ^ 2)) π :=
    ((b2.const_mul _).indicator hBm.compl).integrable π
  have i12 : Integrable (fun x => 4 * ‖gradient g x‖ ^ 2 +
      (Metric.ball (0 : Point d) (2 * Real.sqrt d)).indicator
        (fun x => (8 * K + 1) * d * g x ^ 2) x) π := i1.add i2
  unfold lyapQ energy
  rw [integral_sub i12 i3, integral_add i1 i2, integral_indicator hBm,
    integral_indicator hBm.compl, integral_const_mul, integral_const_mul, integral_const_mul]

end

section

variable {d : ℕ}

/-! ### From the log-Sobolev inequality to the Poincaré inequality -/

theorem gradient_sub_const (f : Point d → ℝ) (a : ℝ) :
    gradient (fun x => f x - a) = gradient f := by
  funext x
  unfold gradient
  rw [fderiv_sub_const]

theorem exists_bound_of_compactSupport {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    (∃ C : ℝ, ∀ x, |f x| ≤ C) ∧ ∃ G : ℝ, ∀ x, ‖gradient f x‖ ≤ G := by
  constructor
  · obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hc
    exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩
  · have hcg : HasCompactSupport (gradient f) := by
      have e : gradient f =
          (InnerProductSpace.toDual ℝ (Point d)).symm ∘ fderiv ℝ f := rfl
      rw [e]
      exact (hc.fderiv ℝ).comp_left (map_zero _)
    exact (continuous_gradient (hf.of_le (by simp))).bounded_above_of_compact_support hcg

theorem gradient_one_add_mul {f : Point d → ℝ} (hf : Differentiable ℝ f) (a ε : ℝ)
    (x : Point d) : gradient (fun y => 1 + ε * (f y - a)) x = ε • gradient f x := by
  have h1 := hasGradientAt_iff_hasFDerivAt.mp (hf x).hasGradientAt
  have h2 := ((h1.sub_const a).const_mul ε).const_add 1
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (h2.congr_fderiv ?_))
  ext v
  simp

theorem energy_one_add_mul (μ : Measure (Point d)) {f : Point d → ℝ} (hf : Differentiable ℝ f)
    (a ε : ℝ) : energy μ (fun y => 1 + ε * (f y - a)) = ε ^ 2 * energy μ f := by
  unfold energy
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show ‖gradient (fun y => 1 + ε * (f y - a)) x‖ ^ 2 = ε ^ 2 * ‖gradient f x‖ ^ 2
  rw [gradient_one_add_mul hf, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- A log-Sobolev inequality for smooth functions implies the Poincaré inequality with the same
constant, for bounded smooth functions. -/
theorem pi_of_lsi {μ : Measure (Point d)} [IsProbabilityMeasure μ] {α : ℝ}
    (hLSI : SatisfiesLSISmooth μ α) {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ ≤ 1 / α * energy μ f := by
  have hfB : BM f := ⟨hf.continuous.measurable, C, hC⟩
  have hC0 : 0 ≤ C := (abs_nonneg (f 0)).trans (hC 0)
  have hfi := hfB.integrable μ
  generalize ha : ∫ y, f y ∂μ = a
  have ha_le : |a| ≤ C := by
    rw [← ha]
    have h1 : |∫ y, f y ∂μ| ≤ ∫ y, |f y| ∂μ := by
      have := norm_integral_le_integral_norm (μ := μ) f
      simpa [Real.norm_eq_abs] using this
    have h2 : ∫ y, |f y| ∂μ ≤ ∫ _, C ∂μ :=
      integral_mono hfi.abs (integrable_const C) hC
    rw [integral_const, probReal_univ, one_smul] at h2
    exact h1.trans h2
  have hh : BM (fun x => f x - a) := by
    have h := hfB.add (BM.const (-a))
    simpa [sub_eq_add_neg] using h
  have hhC : ∀ x, |f x - a| ≤ 2 * C := fun x => by
    have h := abs_sub (f x) a
    linarith [hC x]
  have hmean : ∫ x, (f x - a) ∂μ = 0 := by
    rw [integral_sub hfi (integrable_const a), integral_const, probReal_univ, one_smul, ha,
      sub_self]
  have key := two_mul_integral_sq_le (μ := μ) hh (by linarith : (0 : ℝ) ≤ 2 * C) hhC hmean
    (A := 2 / α * energy μ f) (fun ε _ _ => by
      have h1 : ent μ (fun x => (1 + ε * (f x - a)) ^ 2) ≤
          2 / α * energy μ (fun y => 1 + ε * (f y - a)) :=
        hLSI _ (contDiff_const.add (contDiff_const.mul (hf.sub contDiff_const)))
      rw [energy_one_add_mul μ (hf.differentiable (by simp)), ent_eq_Ent] at h1
      have e : 2 / α * (ε ^ 2 * energy μ f) = ε ^ 2 * (2 / α * energy μ f) := by ring
      rw [e] at h1
      exact h1)
  have e2 : 1 / α * energy μ f = (2 / α * energy μ f) / 2 := by ring
  rw [e2]
  linarith

theorem integral_cond (π : Measure (Point d)) (B : Set (Point d)) (F : Point d → ℝ) :
    ∫ x, F x ∂(π[|B]) = (π.real B)⁻¹ * ∫ x in B, F x ∂π := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
  rfl

/-- The local log-Sobolev inequality on a set `B` controls the fluctuation on `B` around the
conditional mean. -/
theorem inside_pi {π : Measure (Point d)} [IsProbabilityMeasure π] {B : Set (Point d)}
    (hB0 : π B ≠ 0) {α : ℝ} (hα : 0 < α) (hLSI : SatisfiesLSISmooth (π[|B]) α)
    {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {G : ℝ}
    (hG : ∀ x, ‖gradient f x‖ ≤ G) :
    ∫ x in B, (f x - ∫ y, f y ∂(π[|B])) ^ 2 ∂π ≤ 1 / α * energy π f := by
  have hP : IsProbabilityMeasure (π[|B]) := cond_isProbabilityMeasure hB0
  have h1 := pi_of_lsi hLSI hf hC
  generalize ∫ y, f y ∂(π[|B]) = a at h1 ⊢
  have e : energy (π[|B]) f = (π.real B)⁻¹ * ∫ x in B, ‖gradient f x‖ ^ 2 ∂π :=
    integral_cond π B _
  rw [integral_cond, e] at h1
  have hpos : 0 < π.real B := by
    rw [Measure.real]
    exact ENNReal.toReal_pos hB0 (measure_ne_top π B)
  have b1 : BM (fun x => ‖gradient f x‖ ^ 2) :=
    ⟨((continuous_gradient (hf.of_le (by simp))).norm.pow 2).measurable, G ^ 2, fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hG x) 2⟩
  have h3 : ∫ x in B, ‖gradient f x‖ ^ 2 ∂π ≤ energy π f :=
    setIntegral_le_integral (b1.integrable π) (ae_of_all _ fun x => sq_nonneg _)
  have h4 : (π.real B)⁻¹ * ∫ x in B, (f x - a) ^ 2 ∂π ≤
      (π.real B)⁻¹ * (1 / α * ∫ x in B, ‖gradient f x‖ ^ 2 ∂π) := by
    calc _ ≤ 1 / α * ((π.real B)⁻¹ * ∫ x in B, ‖gradient f x‖ ^ 2 ∂π) := h1
      _ = _ := by ring
  have h5 := le_of_mul_le_mul_left h4 (inv_pos.mpr hpos)
  exact h5.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

theorem var_le_integral_sub_sq {π : Measure (Point d)} [IsProbabilityMeasure π]
    {f : Point d → ℝ} (hf : BM f) (a : ℝ) : var π f ≤ ∫ x, (f x - a) ^ 2 ∂π := by
  have i1 := hf.integrable π
  have i2 := hf.sq.integrable π
  have i3 : Integrable (fun x => 2 * a * f x) π := i1.const_mul _
  have i4 : Integrable (fun x => f x ^ 2 - 2 * a * f x) π := i2.sub i3
  have e : ∫ x, (f x - a) ^ 2 ∂π = ∫ x, f x ^ 2 ∂π - 2 * a * ∫ x, f x ∂π + a ^ 2 := by
    have e0 : (fun x => (f x - a) ^ 2) = fun x => f x ^ 2 - 2 * a * f x + a ^ 2 := by
      funext x
      ring
    rw [e0, integral_add i4 (integrable_const _), integral_sub i2 i3, integral_const_mul,
      integral_const, probReal_univ, one_smul]
  unfold var
  rw [e]
  nlinarith [sq_nonneg (∫ x, f x ∂π - a)]

/-! ### The Lyapunov inequality -/

variable (ϱ χ : ℝ → ℝ)

/-- Integrating the divergence of `x g² w` gives `∫ Q dπ_u ≥ 0`. -/
theorem lyapunov {d : ℕ} (hd : 1 ≤ d) {t : ℝ} {u : Point d}
    (hb : ContDiff ℝ ∞ (capBump ϱ χ d t u)) {M : ℝ} (hM : ∀ x, capBump ϱ χ d t u x ≤ M)
    {Gb : ℝ} (hGb0 : 0 ≤ Gb) (hGb : ∀ x, ‖fderiv ℝ (capBump ϱ χ d t u) x‖ ≤ Gb) {K : ℝ}
    (hK0 : 0 ≤ K)
    (hbr : ∀ x : Point d, (2 * Real.sqrt d ≤ ‖x‖ → fderiv ℝ (capBump ϱ χ d t u) x x = 0) ∧
      (‖x‖ < 2 * Real.sqrt d → |fderiv ℝ (capBump ϱ χ d t u) x x| ≤ 8 * K * d))
    (hZ : 1 ≤ capZ ϱ χ d t u) {g : Point d → ℝ} (hg : ContDiff ℝ ∞ g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) {G₁ : ℝ} (hG₁ : ∀ x, ‖gradient g x‖ ≤ G₁) :
    0 ≤ ∫ x, lyapQ g K x ∂(capPi ϱ χ d t u) := by
  have hC0 : 0 ≤ C := (abs_nonneg (g 0)).trans (hC 0)
  have hG0 : 0 ≤ G₁ := (norm_nonneg (gradient g 0)).trans (hG₁ 0)
  have hbd : Differentiable ℝ (capBump ϱ χ d t u) := hb.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hpos : 0 ≤ C ^ 2 * Gb + 2 * C * G₁ + 3 / 2 * C ^ 2 := by positivity
  have hL1 : C ^ 2 ≤ C ^ 2 + (C ^ 2 * Gb + 2 * C * G₁ + 3 / 2 * C ^ 2) := by linarith
  have hL2 : C ^ 2 * Gb + 2 * C * G₁ + 3 / 2 * C ^ 2 ≤
      C ^ 2 + (C ^ 2 * Gb + 2 * C * G₁ + 3 / 2 * C ^ 2) := by nlinarith [sq_nonneg C]
  have hGs : ContDiff ℝ 1 (fun y => g y ^ 2 * wt ϱ χ d t u y) :=
    ((hg.pow 2).mul (contDiff_wt ϱ χ hb)).of_le (by simp)
  have b0 := sq_mul_wt_bound ϱ χ hM hC hL1
  have b1 := fderiv_sq_mul_wt_bound ϱ χ hM hbd hGb0 hGb hgd hC0 hC hG0 hG₁ hL2
  obtain ⟨i1, e1⟩ := integral_fderiv_self hGs b0 b1
  have iG : Integrable (fun y => g y ^ 2 * wt ϱ χ d t u y) :=
    integrable_of_gauss_bound hGs.continuous (by norm_num) b0
  have iG' : Integrable (fun y => (d : ℝ) * (g y ^ 2 * wt ϱ χ d t u y)) := iG.const_mul _
  have hP : ∀ x, wt ϱ χ d t u x * lyapP g (capBump ϱ χ d t u) x =
      fderiv ℝ (fun y => g y ^ 2 * wt ϱ χ d t u y) x x + d * (g x ^ 2 * wt ϱ χ d t u x) := by
    intro x
    rw [fderiv_sq_mul_wt_apply ϱ χ (hgd x) (hbd x) x, real_inner_self_eq_norm_sq]
    unfold lyapP
    ring
  have iP : Integrable (fun x => wt ϱ χ d t u x * lyapP g (capBump ϱ χ d t u) x) :=
    (i1.add iG').congr (ae_of_all _ fun x => (hP x).symm)
  have eP : ∫ x, wt ϱ χ d t u x * lyapP g (capBump ϱ χ d t u) x = 0 := by
    rw [integral_congr_ae (ae_of_all _ hP), integral_add i1 iG', e1, integral_const_mul]
    ring
  have iQ : Integrable (fun x => wt ϱ χ d t u x * lyapQ g K x) := by
    refine Integrable.mono' ((integrable_exp_neg_sq d (by norm_num : (0 : ℝ) < 3 / 4)).const_mul
      (Real.exp M * (4 * G₁ ^ 2 + (8 * K + 1) * d * C ^ 2 + 4 * d * C ^ 2)))
      ((contDiff_wt ϱ χ hb).continuous.measurable.mul (measurable_lyapQ hg K)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_nonneg ϱ χ t u x)]
    calc wt ϱ χ d t u x * |lyapQ g K x|
        ≤ Real.exp M * Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) *
            (4 * G₁ ^ 2 + (8 * K + 1) * d * C ^ 2 + 4 * d * C ^ 2) :=
          mul_le_mul (wt_le ϱ χ hM x) (abs_lyapQ_le hK0 hC hG₁ x) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hmono : (0 : ℝ) ≤ ∫ x, wt ϱ χ d t u x * lyapQ g K x := by
    rw [← eP]
    exact integral_mono iP iQ fun x =>
      mul_le_mul_of_nonneg_left (lyapP_le_lyapQ hd hbr x) (wt_nonneg ϱ χ t u x)
  rw [integral_capPi ϱ χ hb.continuous.measurable (lt_of_lt_of_le one_pos hZ)]
  have e : (fun x : Point d => Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) *
      (Real.exp (capBump ϱ χ d t u x) * lyapQ g K x)) =
      fun x => wt ϱ χ d t u x * lyapQ g K x := by
    funext x
    unfold wt
    ring
  rw [e]
  exact mul_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hZ)) hmono)

/-! ### Assembly -/

theorem resistance_facts {u : Point d} {t cm cp : ℝ} (ht : 4 ≤ t) (hcm : 0 < cm) (hcp : 0 < cp)
    (h : cm * (Real.exp (-t ^ 2 / 2) / t) ≤ capTail d u t ∧
      capTail d u t ≤ cp * (Real.exp (-t ^ 2 / 2) / t)) :
    0 < resistance d u t ∧ 1 ≤ cp * resistance d u t := by
  have ht0 : 0 < t := by linarith
  have he : 0 < Real.exp (-t ^ 2 / 2) / t := div_pos (Real.exp_pos _) ht0
  have hp : 0 < capTail d u t := lt_of_lt_of_le (mul_pos hcm he) h.1
  have hpt : 0 < capTail d u t * t ^ 2 := by positivity
  have hle : capTail d u t * t ^ 2 ≤ cp := by
    have h1 : Real.exp (-t ^ 2 / 2) / t * t ^ 2 ≤ 1 := by
      have e : Real.exp (-t ^ 2 / 2) / t * t ^ 2 = t * Real.exp (-t ^ 2 / 2) := by
        field_simp
      rw [e]
      have h2 : t ≤ Real.exp (t ^ 2 / 2) := by
        have h3 := Real.add_one_le_exp (t ^ 2 / 2)
        nlinarith [sq_nonneg (t - 1)]
      have h4 : Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 2) = 1 := by
        rw [← Real.exp_add]
        have : -t ^ 2 / 2 + t ^ 2 / 2 = 0 := by ring
        rw [this, Real.exp_zero]
      nlinarith [Real.exp_pos (-t ^ 2 / 2), Real.exp_pos (t ^ 2 / 2)]
    calc capTail d u t * t ^ 2 ≤ cp * (Real.exp (-t ^ 2 / 2) / t) * t ^ 2 :=
          mul_le_mul_of_nonneg_right h.2 (by positivity)
      _ = cp * (Real.exp (-t ^ 2 / 2) / t * t ^ 2) := by ring
      _ ≤ cp * 1 := mul_le_mul_of_nonneg_left h1 hcp.le
      _ = cp := mul_one cp
  unfold resistance
  refine ⟨by positivity, ?_⟩
  rw [mul_one_div, le_div_iff₀ hpt, one_mul]
  exact hle

theorem final_arith {IB Ic E Rt c12 cp K dd V : ℝ} (hdd : 1 ≤ dd) (hc12 : 0 < c12)
    (hK : 0 ≤ K) (hRt1 : 1 ≤ cp * Rt) (hE : 0 ≤ E)
    (hin : IB ≤ (Rt + 4) / c12 * E)
    (hQ : 0 ≤ 4 * E + (8 * K + 1) * dd * IB - 4 * dd * Ic) (hV : V ≤ IB + Ic) :
    V ≤ ((1 + (8 * K + 1) / 4) * (1 + 4 * cp) / c12 + cp) * Rt * E := by
  have hd0 : 0 < dd := by linarith
  have h1 : 4 * Ic ≤ 4 * E + (8 * K + 1) * IB := by
    have h : dd * (4 * Ic) ≤ dd * (4 * E + (8 * K + 1) * IB) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ dd - 1) hE]
    exact le_of_mul_le_mul_left h hd0
  have h2 : (Rt + 4) / c12 * E ≤ (1 + 4 * cp) / c12 * (Rt * E) := by
    have h : (Rt + 4) / c12 ≤ (1 + 4 * cp) * Rt / c12 := by
      gcongr
      nlinarith
    calc (Rt + 4) / c12 * E ≤ (1 + 4 * cp) * Rt / c12 * E := mul_le_mul_of_nonneg_right h hE
      _ = _ := by ring
  have h3 : E ≤ cp * Rt * E := by nlinarith
  have hk : 0 ≤ 1 + (8 * K + 1) / 4 := by positivity
  have h4 : (1 + (8 * K + 1) / 4) * IB ≤
      (1 + (8 * K + 1) / 4) * ((1 + 4 * cp) / c12 * (Rt * E)) :=
    mul_le_mul_of_nonneg_left (hin.trans h2) hk
  calc V ≤ IB + Ic := hV
    _ ≤ (1 + (8 * K + 1) / 4) * IB + E := by linarith
    _ ≤ (1 + (8 * K + 1) / 4) * ((1 + 4 * cp) / c12 * (Rt * E)) + cp * Rt * E :=
        add_le_add h4 h3
    _ = _ := by ring

theorem main_step {d : ℕ} (hd : 1 ≤ d) {t : ℝ} {u : Point d}
    (hb : ContDiff ℝ ∞ (capBump ϱ χ d t u)) {M : ℝ} (hM : ∀ x, capBump ϱ χ d t u x ≤ M)
    {Gb : ℝ} (hGb0 : 0 ≤ Gb) (hGb : ∀ x, ‖fderiv ℝ (capBump ϱ χ d t u) x‖ ≤ Gb) {K : ℝ}
    (hK0 : 0 ≤ K)
    (hbr : ∀ x : Point d, (2 * Real.sqrt d ≤ ‖x‖ → fderiv ℝ (capBump ϱ χ d t u) x x = 0) ∧
      (‖x‖ < 2 * Real.sqrt d → |fderiv ℝ (capBump ϱ χ d t u) x x| ≤ 8 * K * d))
    (hZ : 1 ≤ capZ ϱ χ d t u)
    (hden : gamma0 d = (capPi ϱ χ d t u).withDensity
      (fun x => ENNReal.ofReal (capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x))))
    (hle : ∀ x, capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x) ≤ 3.1) {c12 cp : ℝ}
    (hc12 : 0 < c12) (hcp : 0 < cp) (hRt : 0 < resistance d u t)
    (hRt1 : 1 ≤ cp * resistance d u t)
    (hloc : SatisfiesLSISmooth
      ((capPi ϱ χ d t u)[|Metric.ball (0 : Point d) (2 * Real.sqrt d)])
      (c12 / (resistance d u t + (2 * Real.sqrt d) ^ 2 / d))) :
    SatisfiesPI (capPi ϱ χ d t u)
      (1 / ((1 + (8 * K + 1) / 4) * (1 + 4 * cp) / c12 + cp) / resistance d u t) := by
  intro f hf hc
  have hP := capPi_isProbabilityMeasure ϱ χ hZ
  obtain ⟨⟨C, hC⟩, ⟨G, hG⟩⟩ := exists_bound_of_compactSupport hf hc
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
  have hsq : (2 * Real.sqrt d) ^ 2 = 4 * d := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    ring
  have hsq4 : (2 * Real.sqrt d) ^ 2 / d = 4 := by
    rw [hsq]
    field_simp
  rw [hsq4] at hloc
  have hBm : MeasurableSet (Metric.ball (0 : Point d) (2 * Real.sqrt d)) :=
    Metric.isOpen_ball.measurableSet
  have hball := capPi_ball_ge ϱ χ hd hZ hden hle (by positivity : 0 ≤ 2 * Real.sqrt d)
    (le_of_eq hsq.symm)
  have hB0 : capPi ϱ χ d t u (Metric.ball (0 : Point d) (2 * Real.sqrt d)) ≠ 0 := by
    intro h0
    rw [Measure.real, h0] at hball
    norm_num at hball
  have hα : 0 < c12 / (resistance d u t + 4) := by positivity
  have hin := inside_pi hB0 hα hloc hf hC hG
  rw [one_div_div] at hin
  generalize ∫ y, f y ∂((capPi ϱ χ d t u)[|Metric.ball (0 : Point d) (2 * Real.sqrt d)]) = a
    at hin
  have hgs : ContDiff ℝ ∞ (fun x => f x - a) := hf.sub contDiff_const
  have hgC : ∀ x, |f x - a| ≤ C + |a| := fun x => by
    have h := abs_sub (f x) a
    linarith [hC x]
  have hgG : ∀ x, ‖gradient (fun x => f x - a) x‖ ≤ G := fun x => by
    rw [gradient_sub_const]
    exact hG x
  have hQ := lyapunov ϱ χ hd hb hM hGb0 hGb hK0 hbr hZ hgs hgC hgG
  rw [integral_lyapQ (capPi ϱ χ d t u) hgs K hgC hgG] at hQ
  have hen : energy (capPi ϱ χ d t u) (fun x => f x - a) = energy (capPi ϱ χ d t u) f := by
    unfold energy
    rw [gradient_sub_const]
  rw [hen] at hQ
  have hfB : BM f := ⟨hf.continuous.measurable, C, hC⟩
  have hgB : BM (fun x => (f x - a) ^ 2) :=
    BM.sq (F := fun x => f x - a) ⟨hgs.continuous.measurable, C + |a|, hgC⟩
  have hsplit := integral_add_compl hBm (hgB.integrable (capPi ϱ χ d t u))
  have hvar := var_le_integral_sub_sq (π := capPi ϱ χ d t u) hfB a
  rw [← hsplit] at hvar
  have hE : 0 ≤ energy (capPi ϱ χ d t u) f := integral_nonneg fun x => sq_nonneg _
  have hfin := final_arith hd' hc12 hK0 hRt1 hE hin hQ hvar
  have hMpos : 0 < (1 + (8 * K + 1) / 4) * (1 + 4 * cp) / c12 + cp := by positivity
  have e0 : 1 / (1 / ((1 + (8 * K + 1) / 4) * (1 + 4 * cp) / c12 + cp) / resistance d u t) =
      ((1 + (8 * K + 1) / 4) * (1 + 4 * cp) / c12 + cp) * resistance d u t := by
    have h1 := hMpos.ne'
    have h2 := hRt.ne'
    field_simp
  rw [e0]
  exact hfin

end

end SampQueryLB.LSISampling.GlobalPI

open SampQueryLB.LSISampling SampQueryLB.LSISampling.GlobalPI

/-- **Lemma 8.13.** Every `π_u` of the hidden-cap family satisfies `PI(c / R_t)`. -/
theorem solution (ϱ χ : ℝ → ℝ) (hϱ : IsMollifier ϱ) (hχ : IsRadialCutoff χ) :
    ∃ D : ℝ, 0 < D ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ u : Point d, ‖u‖ = 1 →
        SatisfiesPI (capPi ϱ χ d t u) (c / resistance d u t) := by
  obtain ⟨D5, hD5, cm, hcm, cp, hcp, h5⟩ := lemma_8_5
  obtain ⟨D6, hD6, h6⟩ := lemma_8_6 ϱ χ hϱ hχ
  obtain ⟨D12, hD12, c12, hc12, h12⟩ := lemma_8_12 ϱ χ hϱ hχ
  obtain ⟨Db, hDb, hbp⟩ := basic_properties ϱ χ hϱ hχ
  obtain ⟨C2, -, h2⟩ := lemma_8_2 ϱ hϱ
  obtain ⟨K, hK0, hK, hK'⟩ := exists_deriv_cutoff_bound χ hχ
  have hMpos : 0 < (1 + (8 * K + 1) / 4) * (1 + 4 * cp) / c12 + cp := by positivity
  refine ⟨max (max D5 D6) (max (max D12 Db) 1), by positivity,
    1 / ((1 + (8 * K + 1) / 4) * (1 + 4 * cp) / c12 + cp), by positivity, ?_⟩
  intro t ht d hd u hu
  have ht4 : (0 : ℝ) ≤ t ^ 4 := by positivity
  have hD : ∀ D' : ℝ, D' ≤ max (max D5 D6) (max (max D12 Db) 1) → D' * t ^ 4 ≤ (d : ℝ) :=
    fun D' h => (mul_le_mul_of_nonneg_right h ht4).trans hd
  have hd5 := hD D5 ((le_max_left _ _).trans (le_max_left _ _))
  have hd6 := hD D6 ((le_max_right _ _).trans (le_max_left _ _))
  have hd12 := hD D12 ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hdb := hD Db ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have h1d := hD 1 ((le_max_right _ _).trans (le_max_right _ _))
  have ht2 : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ (by linarith)
  have htd : t ^ 2 ≤ (d : ℝ) := by nlinarith
  have hd1 : 1 ≤ d := by
    have h3 : (1 : ℝ) ≤ d := by linarith
    exact_mod_cast h3
  obtain ⟨-, -, -, htail, -⟩ := h5 t ht d hd5 u hu
  obtain ⟨hRt, hRt1⟩ := resistance_facts ht hcm hcp htail
  obtain ⟨hZ, hden, hle, -⟩ := (h6 t ht d hd6).2 u hu
  obtain ⟨hV, -⟩ := hbp t ht d hdb u hu
  obtain ⟨-, -, hh, -⟩ := h2 t ht
  have hb := contDiff_capBump ϱ χ hV
  obtain ⟨Gb, hGb0, hGb⟩ := exists_fderiv_bound hb (hasCompactSupport_capBump ϱ χ hχ hd1 t u)
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd1)
  have hbr := fun x => fderiv_capBump_self_bounds ϱ χ hd1 (hb.differentiable (by simp))
    (hχ.smooth.differentiable (by simp)) hh hK0 hK hK' htd x
  exact main_step ϱ χ hd1 hb (fun x => (capBump_bounds ϱ χ hχ hh u x).2) hGb0 hGb hK0 hbr hZ.1
    hden hle hc12 hcp hRt hRt1 (h12 t ht d hd12 u hu (2 * Real.sqrt d) (by positivity))
