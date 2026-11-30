-- Prove2me | solution 1 for SampQueryLB.LSISampling.lemma_8_12
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-11-30T16:05:31.124875+00:00
-- url     : https://prove2.me/submissions/1f9163fe-e572-4811-ba0b-5c7eeede5f9c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_ed.hex_7b.Def_SampQueryLB_WarmSLC_Experiments
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap
import Definitions.hex_b3.hex_80.Def_SampQueryLB_LSISampling_AngularLaw
import Theorems.hex_ce.hex_ae.Thm_GaussianLSI_gaussian_logSobolev_W12_pi
import Theorems.hex_09.hex_3c.Thm_SampQueryLB_LSISampling_lemma_8_2
import Theorems.hex_d9.hex_2a.Thm_SampQueryLB_LSISampling_lemma_8_5
import Theorems.hex_01.hex_e2.Thm_SampQueryLB_LSISampling_lemma_8_6
import Theorems.hex_23.hex_ca.Thm_SampQueryLB_LSISampling_lemma_8_14

/-!
# Lemma 8.12 — local log-Sobolev inequality

Reduction to

* `lemma_8_14` — the angular inequalities: the law `μ_{r,β}` on the sphere of radius `r`
  satisfies `LSI(c d / (r² R_t))` for `0 ≤ β ≤ 1` and `LSI(c d / r²)` for `β = 0`;
* `lemma_8_6` — `1 ≤ Z_β ≤ 3.1` for the angular normalizers and `1 ≤ Z_u`;
* `lemma_8_5` — the law of the latitude under `γ₀` and `c₋ e^{-t²/2}/t ≤ p_d(t) ≤ c₊ e^{-t²/2}/t`;
* `lemma_8_2` — continuity of the hinge and `0 ≤ h_t ≤ 4t²`;
* `GaussianLSI.gaussian_logSobolev_W12_pi` — the Gaussian log-Sobolev inequality.

In polar coordinates `x = rθ` the conditioned target `μ = π_u(· | B_R)` has a radial marginal
with density proportional to `1_{r<R} A(r)` with respect to the radial marginal of `γ₀`, where
`A(r) = ∫ exp(χ(r/√d) h_t(√d u·θ)) ω(dθ) ∈ [1, 3.1]`, and its conditional law on the sphere of
radius `r` is `σ_r = μ_{r, χ(r/√d)}`. The entropy of `f²` splits into the average of the
entropies on the spheres, bounded by Lemma 8.14, and the entropy of the radial function
`M(r) = ∫ f² dσ_r`. The latter is bounded by the Gaussian log-Sobolev inequality for the radial
function `√(M + ε)` and the bounds on `A`. The derivative of `M` is estimated by the Cauchy–Schwarz
inequality and the Poincaré inequality on the spheres (the two-scale argument).
-/

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace SampQueryLB.LSISampling.LocalLSI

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

/-! ### The function `Ψ` and the variational formula for the entropy -/

section Entropy

variable {X : Type*} [MeasurableSpace X]

theorem BM.sub {F G : X → ℝ} (hF : BM F) (hG : BM G) : BM (fun x => F x - G x) := by
  have h := hF.add (hG.const_mul (-1))
  have e : (fun x => F x + -1 * G x) = fun x => F x - G x := by
    funext x
    ring
  rwa [e] at h

/-- `Ψ_s(y) = y log y − y log s − y + s`. -/
noncomputable def Psi (s y : ℝ) : ℝ := y * Real.log y - y * Real.log s - y + s

theorem Psi_nonneg {s y : ℝ} (hs : 0 < s) (hy : 0 ≤ y) : 0 ≤ Psi s y := by
  unfold Psi
  rcases hy.eq_or_lt with h | h
  · rw [← h]
    simp only [zero_mul, sub_zero, zero_add]
    exact hs.le
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hs h)
    rw [Real.log_div hs.ne' h.ne'] at h1
    have h2 : y * (Real.log s - Real.log y) ≤ y * (s / y - 1) :=
      mul_le_mul_of_nonneg_left h1 h.le
    have h3 : y * (s / y - 1) = s - y := by field_simp
    have h4 : y * (Real.log s - Real.log y) = y * Real.log s - y * Real.log y := by ring
    linarith

theorem continuous_Psi (s : ℝ) : Continuous (Psi s) := by
  unfold Psi
  exact ((Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).sub
    continuous_id).add continuous_const

theorem integral_Psi {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℝ} (hg : BM g) (s : ℝ) :
    ∫ x, Psi s (g x) ∂μ =
      ∫ x, g x * Real.log (g x) ∂μ - (∫ x, g x ∂μ) * Real.log s - ∫ x, g x ∂μ + s := by
  have i1 := hg.mul_log.integrable μ
  have i2 : Integrable (fun x => g x * Real.log s) μ := (hg.integrable μ).mul_const _
  have i3 := hg.integrable μ
  have i12 : Integrable (fun x => g x * Real.log (g x) - g x * Real.log s) μ := i1.sub i2
  have i123 : Integrable (fun x => g x * Real.log (g x) - g x * Real.log s - g x) μ :=
    i12.sub i3
  unfold Psi
  rw [integral_add i123 (integrable_const s), integral_sub i12 i3, integral_sub i1 i2,
    integral_mul_const, integral_const, probReal_univ, one_smul]

theorem Ent_le_integral_Psi {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℝ} (hg : BM g)
    (hg0 : ∀ x, 0 ≤ g x) {s : ℝ} (hs : 0 < s) : Ent μ g ≤ ∫ x, Psi s (g x) ∂μ := by
  rw [integral_Psi hg s]
  have hm : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg0
  have h := Psi_nonneg hs hm
  unfold Psi at h
  unfold Ent
  linarith

theorem Ent_eq_integral_Psi {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℝ} (hg : BM g) :
    Ent μ g = ∫ x, Psi (∫ x, g x ∂μ) (g x) ∂μ := by
  rw [integral_Psi hg]
  unfold Ent
  ring

/-! ### Adding a constant inside the entropy -/

theorem mul_log_add_le {y ε : ℝ} (hy : 0 ≤ y) (hε : 0 < ε) :
    y * Real.log y + ε * Real.log ε ≤ (y + ε) * Real.log (y + ε) := by
  have h2 : ε * Real.log ε ≤ ε * Real.log (y + ε) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hε (by linarith)) hε.le
  have e : (y + ε) * Real.log (y + ε) = y * Real.log (y + ε) + ε * Real.log (y + ε) := by ring
  rcases hy.eq_or_lt with h | h
  · rw [← h]
    simp
  · have h1 : y * Real.log y ≤ y * Real.log (y + ε) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) h.le
    rw [e]
    linarith

theorem shift_aux {m ε : ℝ} (hm : 0 ≤ m) (hε : 0 < ε) :
    (m + ε) * Real.log (m + ε) - m * Real.log m - ε * Real.log ε ≤
      ε + ε * Real.log ((m + ε) / ε) := by
  rw [Real.log_div (by linarith) hε.ne']
  have e : (m + ε) * Real.log (m + ε) - m * Real.log m - ε * Real.log ε =
      m * (Real.log (m + ε) - Real.log m) + ε * (Real.log (m + ε) - Real.log ε) := by ring
  rw [e]
  rcases hm.eq_or_lt with h | h
  · rw [← h]
    simp only [zero_mul, zero_add]
    linarith
  · have h3 : Real.log (m + ε) - Real.log m ≤ ε / m := by
      have h5 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < m + ε) h)
      rw [Real.log_div (by linarith) h.ne'] at h5
      have e2 : (m + ε) / m - 1 = ε / m := by field_simp; ring
      linarith
    have h4 : m * (Real.log (m + ε) - Real.log m) ≤ ε := by
      calc m * (Real.log (m + ε) - Real.log m) ≤ m * (ε / m) :=
            mul_le_mul_of_nonneg_left h3 h.le
        _ = ε := by field_simp
    linarith

/-- `Ent(g) ≤ Ent(g + ε) + ε + ε log((m + ε)/ε)`, with `m` the mean of `g`. -/
theorem Ent_le_Ent_add {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℝ} (hg : BM g)
    (hg0 : ∀ x, 0 ≤ g x) {ε : ℝ} (hε : 0 < ε) :
    Ent μ g ≤ Ent μ (fun x => g x + ε) + ε + ε * Real.log ((∫ x, g x ∂μ + ε) / ε) := by
  have hgε : BM (fun x => g x + ε) := hg.add (BM.const ε)
  have i1 := hg.mul_log.integrable μ
  have i2 := hgε.mul_log.integrable μ
  have hm : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg0
  have i3 : Integrable (fun x => g x * Real.log (g x) + ε * Real.log ε) μ :=
    i1.add (integrable_const _)
  have h1 : ∫ x, g x * Real.log (g x) ∂μ + ε * Real.log ε ≤
      ∫ x, (g x + ε) * Real.log (g x + ε) ∂μ := by
    have h := integral_mono i3 i2 (fun x => mul_log_add_le (hg0 x) hε)
    rwa [integral_add i1 (integrable_const _), integral_const, probReal_univ, one_smul] at h
  have e1 : ∫ x, (g x + ε) ∂μ = ∫ x, g x ∂μ + ε := by
    rw [integral_add (hg.integrable μ) (integrable_const ε), integral_const, probReal_univ,
      one_smul]
  have h2 := shift_aux hm hε
  unfold Ent
  rw [e1]
  linarith

/-! ### The Cauchy–Schwarz inequality and the core estimate of the two-scale argument -/

theorem sq_integral_mul_le {μ : Measure X} [IsFiniteMeasure μ] {F G : X → ℝ} (hF : BM F)
    (hG : BM G) :
    (∫ x, F x * G x ∂μ) ^ 2 ≤ (∫ x, F x ^ 2 ∂μ) * ∫ x, G x ^ 2 ∂μ := by
  have iFF := hF.sq.integrable μ
  have iGG := hG.sq.integrable μ
  have iFG := (hF.mul hG).integrable μ
  have key : ∀ s : ℝ, 0 ≤ (∫ x, F x ^ 2 ∂μ) * (s * s) + (2 * ∫ x, F x * G x ∂μ) * s +
      ∫ x, G x ^ 2 ∂μ := by
    intro s
    have h : 0 ≤ ∫ x, (s * F x + G x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have e : (fun x => (s * F x + G x) ^ 2) =
        fun x => s ^ 2 * F x ^ 2 + 2 * s * (F x * G x) + G x ^ 2 := by
      funext x
      ring
    have j1 : Integrable (fun x => s ^ 2 * F x ^ 2) μ := iFF.const_mul _
    have j2 : Integrable (fun x => 2 * s * (F x * G x)) μ := iFG.const_mul _
    have j12 : Integrable (fun x => s ^ 2 * F x ^ 2 + 2 * s * (F x * G x)) μ := j1.add j2
    rw [e, integral_add j12 iGG, integral_add j1 j2, integral_const_mul, integral_const_mul] at h
    nlinarith
  have h := discrim_le_zero key
  unfold discrim at h
  nlinarith

theorem integral_sub_const_sq {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : BM f)
    (a : ℝ) :
    ∫ x, (f x - a) ^ 2 ∂μ = ∫ x, f x ^ 2 ∂μ - 2 * a * ∫ x, f x ∂μ + a ^ 2 := by
  have i1 := hf.integrable μ
  have i2 := hf.sq.integrable μ
  have i3 : Integrable (fun x => 2 * a * f x) μ := i1.const_mul _
  have i4 : Integrable (fun x => f x ^ 2 - 2 * a * f x) μ := i2.sub i3
  have e0 : (fun x => (f x - a) ^ 2) = fun x => f x ^ 2 - 2 * a * f x + a ^ 2 := by
    funext x
    ring
  rw [e0, integral_add i4 (integrable_const _), integral_sub i2 i3, integral_const_mul,
    integral_const, probReal_univ, one_smul]

/-- The core estimate of the two-scale argument.  If `0 ≤ H ≤ 2τ`, then
`(2 E[f D] + b Cov(f², H))² ≤ 4 E[f²] (2 E[D²] + 2 b² τ² Var(f))`. -/
theorem twoScale_core {μ : Measure X} [IsProbabilityMeasure μ] {f D H : X → ℝ} (hf : BM f)
    (hD : BM D) (hH : BM H) {τ : ℝ} (hτ : ∀ x, |H x - τ| ≤ τ) (b : ℝ) :
    (2 * ∫ x, f x * D x ∂μ +
        b * (∫ x, f x ^ 2 * H x ∂μ - (∫ x, f x ^ 2 ∂μ) * ∫ x, H x ∂μ)) ^ 2 ≤
      4 * (∫ x, f x ^ 2 ∂μ) *
        (2 * ∫ x, D x ^ 2 ∂μ +
          2 * b ^ 2 * τ ^ 2 * (∫ x, f x ^ 2 ∂μ - (∫ x, f x ∂μ) ^ 2)) := by
  have hM0 : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  obtain ⟨g, hg2⟩ : ∃ g : ℝ, g ^ 2 = ∫ x, f x ^ 2 ∂μ := ⟨_, Real.sq_sqrt hM0⟩
  have c1 := sq_integral_mul_le (μ := μ) hf hD
  have hfm : BM (fun x => f x - g) := hf.sub (BM.const g)
  have hHτ : BM (fun x => H x - τ) := hH.sub (BM.const τ)
  have hfp : BM (fun x => (f x + g) * (H x - τ)) := (hf.add (BM.const g)).mul hHτ
  have c2 := sq_integral_mul_le (μ := μ) hfm hfp
  have e3 := integral_sub_const_sq (μ := μ) hf g
  have e3' := integral_sub_const_sq (μ := μ) hf (-g)
  -- the covariance term
  have j1 : Integrable (fun x => f x ^ 2 * H x) μ := (hf.sq.mul hH).integrable μ
  have j2 : Integrable (fun x => τ * f x ^ 2) μ := (hf.sq.integrable μ).const_mul _
  have j3 : Integrable (fun x => g ^ 2 * H x) μ := (hH.integrable μ).const_mul _
  have j12 : Integrable (fun x => f x ^ 2 * H x - τ * f x ^ 2) μ := j1.sub j2
  have j123 : Integrable (fun x => f x ^ 2 * H x - τ * f x ^ 2 - g ^ 2 * H x) μ := j12.sub j3
  have eB : ∫ x, (f x - g) * ((f x + g) * (H x - τ)) ∂μ =
      ∫ x, f x ^ 2 * H x ∂μ - (∫ x, f x ^ 2 ∂μ) * ∫ x, H x ∂μ := by
    have e : (fun x => (f x - g) * ((f x + g) * (H x - τ))) =
        fun x => f x ^ 2 * H x - τ * f x ^ 2 - g ^ 2 * H x + g ^ 2 * τ := by
      funext x
      ring
    rw [e, integral_add j123 (integrable_const _), integral_sub j12 j3, integral_sub j1 j2,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul, hg2]
    ring
  -- the second factor
  have e4 : ∫ x, ((f x + g) * (H x - τ)) ^ 2 ∂μ ≤
      τ ^ 2 * (∫ x, f x ^ 2 ∂μ + 2 * g * ∫ x, f x ∂μ + g ^ 2) := by
    have hp : BM (fun x => (f x - -g) ^ 2) := (hf.sub (BM.const (-g))).sq
    have hle : ∀ x, ((f x + g) * (H x - τ)) ^ 2 ≤ τ ^ 2 * (f x - -g) ^ 2 := fun x => by
      have h1 := abs_le.mp (hτ x)
      have h2 : (H x - τ) ^ 2 ≤ τ ^ 2 := by nlinarith [h1.1, h1.2]
      have h3 : ((f x + g) * (H x - τ)) ^ 2 = (f x + g) ^ 2 * (H x - τ) ^ 2 := by ring
      rw [h3, sub_neg_eq_add, mul_comm (τ ^ 2)]
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have h := integral_mono (hfp.sq.integrable μ) ((hp.integrable μ).const_mul (τ ^ 2)) hle
    rw [integral_const_mul, e3'] at h
    have e5 : ∫ x, f x ^ 2 ∂μ - 2 * -g * ∫ x, f x ∂μ + (-g) ^ 2 =
        ∫ x, f x ^ 2 ∂μ + 2 * g * ∫ x, f x ∂μ + g ^ 2 := by ring
    rwa [e5] at h
  rw [eB] at c2
  rw [e3] at c2
  have h5 : 0 ≤ ∫ x, f x ^ 2 ∂μ - 2 * g * ∫ x, f x ∂μ + g ^ 2 := by
    rw [← e3]
    exact integral_nonneg fun x => sq_nonneg _
  generalize ∫ x, f x ^ 2 ∂μ = M at *
  generalize ∫ x, f x ∂μ = m at *
  generalize ∫ x, f x * D x ∂μ = a at *
  generalize ∫ x, D x ^ 2 ∂μ = Dq at *
  generalize ∫ x, f x ^ 2 * H x ∂μ - M * ∫ x, H x ∂μ = B at *
  generalize ∫ x, ((f x + g) * (H x - τ)) ^ 2 ∂μ = E4 at *
  have hB2 : B ^ 2 ≤ 4 * τ ^ 2 * M * (M - m ^ 2) := by
    calc B ^ 2 ≤ (M - 2 * g * m + g ^ 2) * E4 := c2
      _ ≤ (M - 2 * g * m + g ^ 2) * (τ ^ 2 * (M + 2 * g * m + g ^ 2)) :=
          mul_le_mul_of_nonneg_left e4 h5
      _ = 4 * τ ^ 2 * M * (M - m ^ 2) := by
          rw [← hg2]
          ring
  have h6 : (2 * a + b * B) ^ 2 ≤ 8 * a ^ 2 + 2 * b ^ 2 * B ^ 2 := by
    nlinarith [sq_nonneg (2 * a - b * B)]
  have h7 : b ^ 2 * B ^ 2 ≤ b ^ 2 * (4 * τ ^ 2 * M * (M - m ^ 2)) :=
    mul_le_mul_of_nonneg_left hB2 (sq_nonneg b)
  calc (2 * a + b * B) ^ 2 ≤ 8 * a ^ 2 + 2 * b ^ 2 * B ^ 2 := h6
    _ ≤ 8 * (M * Dq) + 2 * (b ^ 2 * (4 * τ ^ 2 * M * (M - m ^ 2))) := by linarith
    _ = 4 * M * (2 * Dq + 2 * b ^ 2 * τ ^ 2 * (M - m ^ 2)) := by ring

end Entropy

end

section

variable {d : ℕ}

/-! ### Gradients -/

theorem continuous_gradient {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (gradient f) := by
  have e : gradient f = fun x => (InnerProductSpace.toDual ℝ (Point d)).symm (fderiv ℝ f x) := rfl
  rw [e]
  exact (InnerProductSpace.toDual ℝ (Point d)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

theorem fderiv_eq_inner_gradient (f : Point d → ℝ) (x v : Point d) :
    fderiv ℝ f x v = ⟪gradient f x, v⟫ := by
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]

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

theorem charFun_gamma0_aux (t : Point d) :
    ∫ x : Point d, Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) • Complex.exp (⟪x, t⟫ * Complex.I) =
      (Real.pi / (3 / 4 : ℂ)) ^ (Module.finrank ℝ (Point d) / 2 : ℂ) *
        Complex.exp (-(‖t‖ ^ 2 / 3 : ℝ)) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Point d) (b := (3 / 4 : ℂ))
    (by norm_num) Complex.I t
  have e1 : (fun x : Point d =>
      Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) • Complex.exp (⟪x, t⟫ * Complex.I)) =
      fun v : Point d => Complex.exp (-(3 / 4 : ℂ) * ‖v‖ ^ 2 + Complex.I * ⟪t, v⟫) := by
    funext x
    rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm]
    congr 1
    push_cast
    ring
  rw [e1, h]
  congr 2
  rw [Complex.I_sq]
  push_cast
  ring

theorem charFun_gamma0 (t : Point d) :
    charFun (gamma0 d) t = Complex.exp (-(‖t‖ ^ 2 / 3 : ℝ)) := by
  have hP := gamma0_isProbabilityMeasure d
  have key : ∀ s : Point d, charFun (gamma0 d) s =
      (((partition (baseB d))⁻¹).toReal : ℂ) *
        (Real.pi / (3 / 4 : ℂ)) ^ (Module.finrank ℝ (Point d) / 2 : ℂ) *
        Complex.exp (-(‖s‖ ^ 2 / 3 : ℝ)) := by
    intro s
    rw [charFun_apply, integral_gamma0, charFun_gamma0_aux, Complex.real_smul, mul_assoc]
  have h0 := key 0
  rw [charFun_zero, probReal_univ] at h0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    neg_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, Complex.ofReal_one] at h0
  rw [key t, ← h0, one_mul]

/-- `γ₀ = N(0, (2/3) I)` is the image of the standard Gaussian under `x ↦ √(2/3) x`. -/
theorem gamma0_eq_map_stdGaussian (d : ℕ) :
    gamma0 d = (stdGaussian (Point d)).map (fun x : Point d => Real.sqrt (2 / 3) • x) := by
  have hP := gamma0_isProbabilityMeasure d
  have hP2 : IsProbabilityMeasure
      ((stdGaussian (Point d)).map (fun x : Point d => Real.sqrt (2 / 3) • x)) :=
    Measure.isProbabilityMeasure_map (measurable_const_smul _).aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hn : ‖Real.sqrt (2 / 3) • t‖ ^ 2 = 2 / 3 * ‖t‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by norm_num)]
  rw [charFun_gamma0, charFun_map_smul, charFun_stdGaussian]
  congr 1
  rw [← Complex.ofReal_pow, hn]
  push_cast
  ring

/-! ### The Gaussian log-Sobolev inequality for `γ₀` -/

/-- The linear map `y ↦ √(2/3) y` from `ℝ^d` with the product structure to Euclidean space. -/
noncomputable def embed (d : ℕ) : (Fin d → ℝ) →L[ℝ] Point d :=
  Real.sqrt (2 / 3) • ((EuclideanSpace.equiv (Fin d) ℝ).symm : (Fin d → ℝ) →L[ℝ] Point d)

theorem gamma0_eq_map_pi (d : ℕ) :
    gamma0 d = (GaussianMeasure.stdGaussianPi d).map (embed d) := by
  have h : (embed d : (Fin d → ℝ) → Point d) =
      (fun x : Point d => Real.sqrt (2 / 3) • x) ∘ (WithLp.toLp 2) := rfl
  have h2 : stdGaussian (Point d) =
      (GaussianMeasure.stdGaussianPi d).map (WithLp.toLp 2) := map_pi_eq_stdGaussian.symm
  rw [gamma0_eq_map_stdGaussian, h2, Measure.map_map (measurable_const_smul _) (by fun_prop), h]

theorem partialDeriv_comp_embed {f : Point d → ℝ} (hf : Differentiable ℝ f) (i : Fin d)
    (y : Fin d → ℝ) :
    GaussianLSI.partialDeriv i (fun y => f (embed d y)) y =
      Real.sqrt (2 / 3) * (gradient f (embed d y)) i := by
  unfold GaussianLSI.partialDeriv
  have h : fderiv ℝ (fun y => f (embed d y)) y = (fderiv ℝ f (embed d y)).comp (embed d) :=
    ((hf (embed d y)).hasFDerivAt.comp y (embed d).hasFDerivAt).fderiv
  have e : embed d (Pi.single i (1 : ℝ)) =
      Real.sqrt (2 / 3) • EuclideanSpace.single i (1 : ℝ) := rfl
  rw [h, ContinuousLinearMap.comp_apply, fderiv_eq_inner_gradient, e, real_inner_smul_right,
    EuclideanSpace.inner_single_right]
  simp

theorem gradNormSq_comp_embed {f : Point d → ℝ} (hf : Differentiable ℝ f) (y : Fin d → ℝ) :
    GaussianLSI.gradNormSq d (fun y => f (embed d y)) y =
      2 / 3 * ‖gradient f (embed d y)‖ ^ 2 := by
  unfold GaussianLSI.gradNormSq
  simp_rw [partialDeriv_comp_embed hf, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 / 3 by norm_num)]
  rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]

/-- The Gaussian log-Sobolev inequality `LSI(3/2)` for `γ₀ = N(0, (2/3) I)`, for `C¹` functions
that are bounded together with their gradient. -/
theorem gaussian_lsi {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    {G : ℝ} (hG : ∀ x, ‖gradient f x‖ ≤ G) :
    ent (gamma0 d) (fun x => f x ^ 2) ≤ 4 / 3 * energy (gamma0 d) f := by
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hfc : Continuous f := hf.continuous
  have hg1 : ContDiff ℝ 1 (fun y : Fin d → ℝ => f (embed d y)) := hf.comp (embed d).contDiff
  have hgc : Continuous (fun y : Fin d → ℝ => f (embed d y)) := hg1.continuous
  have hcont : ∀ i : Fin d, Continuous
      (fun y => GaussianLSI.partialDeriv i (fun y => f (embed d y)) y) := fun i =>
    (hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hmem : GaussianLSI.MemW12GaussianPi d (fun y => f (embed d y))
      (GaussianMeasure.stdGaussianPi d) := by
    refine ⟨MemLp.of_bound hgc.aestronglyMeasurable C (ae_of_all _ fun y => ?_), fun i => ?_⟩
    · rw [Real.norm_eq_abs]
      exact hC _
    · refine MemLp.of_bound (hcont i).aestronglyMeasurable G (ae_of_all _ fun y => ?_)
      rw [partialDeriv_comp_embed hdiff, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : Real.sqrt (2 / 3) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
      have h2 : |(gradient f (embed d y)) i| ≤ ‖gradient f (embed d y)‖ := by
        have h3 := PiLp.norm_apply_le (gradient f (embed d y)) i
        rwa [Real.norm_eq_abs] at h3
      calc Real.sqrt (2 / 3) * |(gradient f (embed d y)) i| ≤ 1 * G :=
            mul_le_mul h1 (h2.trans (hG _)) (abs_nonneg _) zero_le_one
        _ = G := one_mul G
  have hφ : Continuous (fun u : ℝ => u ^ 2 * Real.log (u ^ 2)) :=
    Real.continuous_mul_log.comp (continuous_pow 2)
  have hlog : Integrable (fun y => (f (embed d y)) ^ 2 * Real.log ((f (embed d y)) ^ 2))
      (GaussianMeasure.stdGaussianPi d) := by
    obtain ⟨K, hK⟩ :=
      (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn hφ.continuousOn
    exact Integrable.mono' (integrable_const K) (hφ.comp hgc).aestronglyMeasurable
      (ae_of_all _ fun y => hK (f (embed d y)) (abs_le.mp (hC _)))
  have key := GaussianLSI.gaussian_logSobolev_W12_pi hmem (hdiff.comp (embed d).differentiable)
    hcont hlog
  have key' : (∫ y, (f (embed d y)) ^ 2 * Real.log ((f (embed d y)) ^ 2)
        ∂(GaussianMeasure.stdGaussianPi d)) -
      (∫ y, (f (embed d y)) ^ 2 ∂(GaussianMeasure.stdGaussianPi d)) *
        Real.log (∫ y, (f (embed d y)) ^ 2 ∂(GaussianMeasure.stdGaussianPi d)) ≤
      2 * ∫ y, GaussianLSI.gradNormSq d (fun y => f (embed d y)) y
        ∂(GaussianMeasure.stdGaussianPi d) := key
  simp_rw [gradNormSq_comp_embed hdiff] at key'
  rw [integral_const_mul] at key'
  have hmeas : AEMeasurable (embed d) (GaussianMeasure.stdGaussianPi d) :=
    (embed d).continuous.measurable.aemeasurable
  have i1 : ∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂(gamma0 d) =
      ∫ y, (f (embed d y)) ^ 2 * Real.log ((f (embed d y)) ^ 2)
        ∂(GaussianMeasure.stdGaussianPi d) := by
    rw [gamma0_eq_map_pi, integral_map hmeas (f := fun x => f x ^ 2 * Real.log (f x ^ 2))
      (hφ.comp hfc).aestronglyMeasurable]
  have i2 : ∫ x, f x ^ 2 ∂(gamma0 d) =
      ∫ y, (f (embed d y)) ^ 2 ∂(GaussianMeasure.stdGaussianPi d) := by
    rw [gamma0_eq_map_pi, integral_map hmeas (f := fun x => f x ^ 2)
      (hfc.pow 2).aestronglyMeasurable]
  have i3 : ∫ x, ‖gradient f x‖ ^ 2 ∂(gamma0 d) =
      ∫ y, ‖gradient f (embed d y)‖ ^ 2 ∂(GaussianMeasure.stdGaussianPi d) := by
    rw [gamma0_eq_map_pi, integral_map hmeas (f := fun x => ‖gradient f x‖ ^ 2)
      ((continuous_gradient hf).norm.pow 2).aestronglyMeasurable]
  unfold ent energy
  rw [i1, i2, i3]
  linarith

end

section

variable {d : ℕ}

/-! ### Polar coordinates -/

/-- The unit sphere of `ℝ^d`. -/
abbrev Sph (d : ℕ) : Type := Metric.sphere (0 : Point d) 1

theorem nontrivial_point (hd : 1 ≤ d) : Nontrivial (Point d) := by
  refine ⟨⟨EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), 0, fun h => ?_⟩⟩
  have h1 : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = 1 := by simp
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

theorem sphereUnif_isProbabilityMeasure (hd : 1 ≤ d) : IsProbabilityMeasure (sphereUnif d) := by
  have hnt : Nontrivial (Point d) := nontrivial_point hd
  unfold sphereUnif
  exact cond_isProbabilityMeasure (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))

theorem norm_smul_sphere {r : ℝ} (hr : 0 ≤ r) (θ : Sph d) : ‖r • (θ : Point d)‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, norm_eq_of_mem_sphere θ, mul_one]

/-- Integration in polar coordinates. -/
theorem integral_polar (hd : 1 ≤ d) {G : Point d → ℝ} (hG : Integrable G) :
    ∫ x, G x = ∫ r : Set.Ioi (0 : ℝ), (∫ θ : Sph d, G ((r : ℝ) • (θ : Point d))
      ∂(volume : Measure (Point d)).toSphere)
      ∂(Measure.volumeIoiPow (Module.finrank ℝ (Point d) - 1)) := by
  have hnt : Nontrivial (Point d) := nontrivial_point hd
  have h0 : (volume : Measure (Point d)) ({0} : Set (Point d)) = 0 := measure_singleton 0
  have hms : MeasurableSet ({0}ᶜ : Set (Point d)) := (measurableSet_singleton 0).compl
  have hae : ∀ᵐ x ∂(volume : Measure (Point d)), x ∈ ({0}ᶜ : Set (Point d)) :=
    compl_mem_ae_iff.mpr h0
  have h1 : ∫ x, G x = ∫ x in ({0}ᶜ : Set (Point d)), G x := by
    rw [Measure.restrict_eq_self_of_ae_mem hae]
  have h2 : ∫ x in ({0}ᶜ : Set (Point d)), G x =
      ∫ x : ({0}ᶜ : Set (Point d)), G (x : Point d)
        ∂((volume : Measure (Point d)).comap (↑)) := (integral_subtype_comap hms G).symm
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (Point d))
  have hemb := (homeomorphUnitSphereProd (Point d)).measurableEmbedding
  have hcomp : ∀ x : ({0}ᶜ : Set (Point d)),
      G (((homeomorphUnitSphereProd (Point d) x).2 : ℝ) •
        ((homeomorphUnitSphereProd (Point d) x).1 : Point d)) = G (x : Point d) := by
    intro x
    rw [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr x.2)]
  have h3 : ∫ x : ({0}ᶜ : Set (Point d)), G (x : Point d)
        ∂((volume : Measure (Point d)).comap (↑)) =
      ∫ p : Sph d × Set.Ioi (0 : ℝ), G ((p.2 : ℝ) • (p.1 : Point d))
        ∂((volume : Measure (Point d)).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (Point d) - 1))) := by
    rw [← hmp.integral_comp hemb
      (fun p : Sph d × Set.Ioi (0 : ℝ) => G ((p.2 : ℝ) • (p.1 : Point d)))]
    exact integral_congr_ae (ae_of_all _ fun x => (hcomp x).symm)
  have hint : Integrable (fun p : Sph d × Set.Ioi (0 : ℝ) => G ((p.2 : ℝ) • (p.1 : Point d)))
      ((volume : Measure (Point d)).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ (Point d) - 1))) := by
    rw [← hmp.integrable_comp_emb hemb]
    have e : ((fun p : Sph d × Set.Ioi (0 : ℝ) => G ((p.2 : ℝ) • (p.1 : Point d))) ∘
        homeomorphUnitSphereProd (Point d)) = G ∘ ((↑) : ({0}ᶜ : Set (Point d)) → Point d) :=
      funext hcomp
    rw [e]
    exact (integrableOn_iff_comap_subtypeVal hms).mp hG.integrableOn
  rw [h1, h2, h3, integral_prod_symm _ hint]

/-- The spherical mean `r ↦ ∫ F(r θ) ω(dθ)`. -/
noncomputable def sphMean (F : Point d → ℝ) (r : ℝ) : ℝ :=
  ∫ θ : Sph d, F (r • (θ : Point d)) ∂(sphereUnif d)

theorem integral_sphereUnif (g : Sph d → ℝ) :
    ∫ θ, g θ ∂(sphereUnif d) =
      (((volume : Measure (Point d)).toSphere Set.univ)⁻¹).toReal *
        ∫ θ, g θ ∂(volume : Measure (Point d)).toSphere := by
  unfold sphereUnif
  rw [ProbabilityTheory.cond, integral_smul_measure, Measure.restrict_univ, smul_eq_mul]

theorem measurable_smul_sphere :
    Measurable (fun p : ℝ × Sph d => p.1 • (p.2 : Point d)) :=
  (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).measurable

theorem measurable_sphMean (hd : 1 ≤ d) {F : Point d → ℝ} (hF : Measurable F) :
    Measurable (sphMean F) := by
  have := sphereUnif_isProbabilityMeasure hd
  have h : StronglyMeasurable (Function.uncurry fun (r : ℝ) (θ : Sph d) => F (r • (θ : Point d))) :=
    (hF.comp measurable_smul_sphere).stronglyMeasurable
  exact h.integral_prod_right.measurable

theorem BM.sphMean (hd : 1 ≤ d) {F : Point d → ℝ} (hF : BM F) : BM (sphMean F) := by
  have := sphereUnif_isProbabilityMeasure hd
  obtain ⟨C, hC⟩ := hF.bdd
  refine ⟨measurable_sphMean hd hF.meas, C, fun r => ?_⟩
  unfold LocalLSI.sphMean
  have h := norm_integral_le_of_norm_le_const (μ := sphereUnif d)
    (f := fun θ : Sph d => F (r • (θ : Point d))) (C := C)
    (ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hC _)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

theorem BM.comp_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {F : Y → ℝ}
    (hF : BM F) {φ : X → Y} (hφ : Measurable φ) : BM (fun x => F (φ x)) := by
  obtain ⟨C, hC⟩ := hF.bdd
  exact ⟨hF.meas.comp hφ, C, fun x => hC _⟩

/-- Averaging over the directions does not change a Gaussian integral. -/
theorem integral_gamma0_polar (hd : 1 ≤ d) {F : Point d → ℝ} (hF : BM F) :
    ∫ x, F x ∂(gamma0 d) = ∫ x, sphMean F ‖x‖ ∂(gamma0 d) := by
  have hnt : Nontrivial (Point d) := nontrivial_point hd
  have hΦ : BM (fun x : Point d => sphMean F ‖x‖) := (hF.sphMean hd).comp_measurable measurable_norm
  have hw := integrable_exp_neg_sq d (show (0 : ℝ) < 3 / 4 by norm_num)
  have hint : ∀ {H : Point d → ℝ}, BM H →
      Integrable (fun x : Point d => Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) * H x) := by
    intro H hH
    obtain ⟨C, hC⟩ := hH.bdd
    refine (hw.mul_const C).mono' ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2))).measurable.mul hH.meas).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hC x) (Real.exp_pos _).le
  rw [integral_gamma0, integral_gamma0]
  congr 1
  simp only [smul_eq_mul]
  rw [integral_polar hd (hint hF), integral_polar hd (hint hΦ)]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  have hr : (0 : ℝ) < r := r.2
  have hfin : ((volume : Measure (Point d)).toSphere Set.univ) ≠ ⊤ := measure_ne_top _ _
  have hne : ((volume : Measure (Point d)).toSphere Set.univ) ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  have hpos : ((volume : Measure (Point d)).toSphere Set.univ).toReal ≠ 0 :=
    (ENNReal.toReal_pos hne hfin).ne'
  simp only [norm_smul_sphere hr.le]
  rw [integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
  unfold sphMean
  rw [integral_sphereUnif, ENNReal.toReal_inv, Measure.real]
  field_simp

theorem gamma0_ae_ne_zero (hd : 1 ≤ d) : ∀ᵐ x ∂(gamma0 d), x ≠ 0 := by
  have hnt : Nontrivial (Point d) := nontrivial_point hd
  have hvol : (volume : Measure (Point d)) {0} = 0 := measure_singleton 0
  have hz : gamma0 d ({0} : Set (Point d)) = 0 := by
    unfold gamma0 gibbs
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ (measurableSet_singleton 0),
      setLIntegral_measure_zero _ _ hvol, mul_zero]
  exact compl_mem_ae_iff.mpr hz

/-- If the spherical means of `F` over spheres of positive radius are all equal to `c`, then
the Gaussian integral of `F` is `c`. -/
theorem integral_gamma0_of_sphMean_const (hd : 1 ≤ d) {F : Point d → ℝ} (hF : BM F) {c : ℝ}
    (h : ∀ r : ℝ, 0 < r → sphMean F r = c) : ∫ x, F x ∂(gamma0 d) = c := by
  have := gamma0_isProbabilityMeasure d
  rw [integral_gamma0_polar hd hF]
  have h1 : (fun x : Point d => sphMean F ‖x‖) =ᵐ[gamma0 d] fun _ => c := by
    filter_upwards [gamma0_ae_ne_zero hd] with x hx
    exact h _ (norm_pos_iff.mpr hx)
  rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul]

/-- The first moments of the uniform measure on the sphere vanish. -/
theorem integral_sphere_linear (hd : 1 ≤ d) (L : Point d →L[ℝ] ℝ) :
    ∫ θ : Sph d, L (θ : Point d) ∂(sphereUnif d) = 0 := by
  have hF : BM (fun x : Point d => L (‖x‖⁻¹ • x)) := by
    refine ⟨L.continuous.measurable.comp (measurable_norm.inv.smul measurable_id), ‖L‖,
      fun x => ?_⟩
    have h1 : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
    calc |L (‖x‖⁻¹ • x)| = ‖L (‖x‖⁻¹ • x)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖L‖ * ‖‖x‖⁻¹ • x‖ := L.le_opNorm _
      _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = ‖L‖ := mul_one _
  have h1 : ∫ x, L (‖x‖⁻¹ • x) ∂(gamma0 d) = ∫ θ : Sph d, L (θ : Point d) ∂(sphereUnif d) := by
    refine integral_gamma0_of_sphMean_const hd hF fun r hr => ?_
    unfold sphMean
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [norm_smul_sphere hr.le]
    rw [inv_smul_smul₀ hr.ne']
  have h2 : ∫ x, L (‖x‖⁻¹ • x) ∂(gamma0 d) = 0 := by
    rw [integral_gamma0]
    have h3 : ∫ x : Point d, Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) • L (‖x‖⁻¹ • x) = 0 := by
      have h4 := integral_neg_eq_self
        (fun x : Point d => Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) • L (‖x‖⁻¹ • x)) volume
      have h5 : (fun x : Point d => Real.exp (-(3 / 4 : ℝ) * ‖-x‖ ^ 2) • L (‖-x‖⁻¹ • -x)) =
          fun x => -(Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) • L (‖x‖⁻¹ • x)) := by
        funext x
        rw [norm_neg, smul_neg, map_neg, smul_neg]
      rw [h5, integral_neg] at h4
      linarith
    rw [h3, smul_zero]
  rw [← h1, h2]

end

section

/-! ### The latitude -/

theorem lat_eq (d : ℕ) (u x : Point d) : lat d u x = Real.sqrt d * (⟪u, x⟫ / ‖x‖) := by
  unfold lat
  split_ifs with h
  · simp [h]
  · rw [mul_div_assoc]

theorem measurable_lat (d : ℕ) (u : Point d) : Measurable (lat d u) := by
  have h : lat d u = fun x => Real.sqrt d * (⟪u, x⟫ / ‖x‖) := funext (lat_eq d u)
  rw [h]
  exact measurable_const.mul ((measurable_const.inner measurable_id).div measurable_norm)

theorem measurable_latDensity (d : ℕ) : Measurable (latDensity d) := by
  unfold latDensity
  exact Measurable.ite (measurableSet_lt measurable_abs measurable_const)
    (measurable_const.mul ((measurable_const.sub
      ((measurable_id.pow_const 2).div_const _)).pow_const _)) measurable_const

theorem latDensity_nonneg {d : ℕ} (hd : 2 ≤ d) (s : ℝ) : 0 ≤ latDensity d s := by
  unfold latDensity
  split_ifs with h
  · have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h1 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma (((d : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h3 : s ^ 2 < (d : ℝ) := by
      have := (Real.lt_sqrt (abs_nonneg s)).mp h
      rwa [sq_abs] at this
    have h4 : 0 ≤ 1 - s ^ 2 / (d : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]
      exact h3.le
    exact mul_nonneg (div_nonneg h1.le (mul_nonneg (Real.sqrt_nonneg _) h2.le))
      (Real.rpow_nonneg h4 _)
  · exact le_refl 0

theorem lat_smul {d : ℕ} (u x : Point d) {c : ℝ} (hc : 0 < c) : lat d u (c • x) = lat d u x := by
  unfold lat
  by_cases hx : x = 0
  · simp [hx]
  · have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
    rw [if_neg hcx, if_neg hx, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp

/-- Integration against the law of the latitude. -/
theorem integral_comp_lat {d : ℕ} {u : Point d}
    (hmap : (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)))
    (hqn : ∀ s, 0 ≤ latDensity d s) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f (lat d u x) ∂gamma0 d = ∫ s, f s * latDensity d s := by
  calc ∫ x, f (lat d u x) ∂gamma0 d = ∫ s, f s ∂((gamma0 d).map (lat d u)) :=
        (integral_map (measurable_lat d u).aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ s, f s ∂(volume.withDensity (fun s => ENNReal.ofReal (latDensity d s))) := by
        rw [hmap]
    _ = ∫ s, (ENNReal.ofReal (latDensity d s)).toReal • f s :=
        integral_withDensity_eq_integral_toReal_smul (measurable_latDensity d).ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f
    _ = ∫ s, f s * latDensity d s := by
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        show (ENNReal.ofReal (latDensity d s)).toReal • f s = f s * latDensity d s
        rw [ENNReal.toReal_ofReal (hqn s), smul_eq_mul, mul_comm]

theorem measurable_capBump {ϱ χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {t : ℝ} {d : ℕ} {u : Point d}
    (hcont : Continuous (hinge ϱ t)) : Measurable (capBump ϱ χ d t u) := by
  unfold capBump
  exact (hχ.smooth.continuous.measurable.comp (measurable_norm.div_const _)).mul
    (hcont.measurable.comp (measurable_lat d u))

/-! ### The angular laws -/

/-- The two properties of the capped hinge that are used. -/
structure HingeOK (ϱ : ℝ → ℝ) (t : ℝ) : Prop where
  cont : Continuous (hinge ϱ t)
  range : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2

section Angular

variable (ϱ : ℝ → ℝ) (d : ℕ) (t : ℝ) (u : Point d)

/-- The hinge as a function on the unit sphere, `θ ↦ h_t(√d u·θ)`. -/
noncomputable def hS (θ : Sph d) : ℝ := hinge ϱ t (Real.sqrt d * ⟪u, (θ : Point d)⟫)

/-- The normalizer of the angular law. -/
noncomputable def angNorm (β : ℝ) : ℝ := ∫ θ, angWeight ϱ d t β u θ ∂(sphereUnif d)

variable {ϱ d t u}

theorem angWeight_eq (β : ℝ) (θ : Sph d) :
    angWeight ϱ d t β u θ = Real.exp (β * hS ϱ d t u θ) := rfl

theorem continuous_hS (h : HingeOK ϱ t) : Continuous (hS ϱ d t u) :=
  h.cont.comp (continuous_const.mul (continuous_const.inner continuous_subtype_val))

theorem hS_nonneg (h : HingeOK ϱ t) (θ : Sph d) : 0 ≤ hS ϱ d t u θ := (h.range _).1

theorem hS_le (h : HingeOK ϱ t) (θ : Sph d) : hS ϱ d t u θ ≤ 4 * t ^ 2 := (h.range _).2

theorem abs_hS_sub (h : HingeOK ϱ t) (θ : Sph d) : |hS ϱ d t u θ - 2 * t ^ 2| ≤ 2 * t ^ 2 := by
  rw [abs_le]
  constructor
  · linarith [hS_nonneg (u := u) h θ]
  · linarith [hS_le (u := u) h θ]

theorem BM_hS (h : HingeOK ϱ t) : BM (hS ϱ d t u) :=
  ⟨(continuous_hS h).measurable, 4 * t ^ 2, fun θ => by
    rw [abs_of_nonneg (hS_nonneg h θ)]
    exact hS_le h θ⟩

theorem continuous_angWeight (h : HingeOK ϱ t) (β : ℝ) : Continuous (angWeight ϱ d t β u) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_hS h))

theorem angWeight_pos (β : ℝ) (θ : Sph d) : 0 < angWeight ϱ d t β u θ := Real.exp_pos _

theorem one_le_angWeight (h : HingeOK ϱ t) {β : ℝ} (hβ : 0 ≤ β) (θ : Sph d) :
    1 ≤ angWeight ϱ d t β u θ := by
  rw [angWeight_eq]
  exact Real.one_le_exp (mul_nonneg hβ (hS_nonneg h θ))

theorem angWeight_le (h : HingeOK ϱ t) (β : ℝ) (θ : Sph d) :
    angWeight ϱ d t β u θ ≤ Real.exp (|β| * (4 * t ^ 2)) := by
  rw [angWeight_eq]
  refine Real.exp_le_exp.mpr ?_
  calc β * hS ϱ d t u θ ≤ |β| * hS ϱ d t u θ :=
        mul_le_mul_of_nonneg_right (le_abs_self β) (hS_nonneg h θ)
    _ ≤ |β| * (4 * t ^ 2) := mul_le_mul_of_nonneg_left (hS_le h θ) (abs_nonneg β)

theorem BM_angWeight (h : HingeOK ϱ t) (β : ℝ) : BM (angWeight ϱ d t β u) :=
  ⟨(continuous_angWeight h β).measurable, Real.exp (|β| * (4 * t ^ 2)), fun θ => by
    rw [abs_of_pos (angWeight_pos β θ)]
    exact angWeight_le h β θ⟩

theorem angNorm_nonneg (β : ℝ) : 0 ≤ angNorm ϱ d t u β :=
  integral_nonneg fun θ => (angWeight_pos β θ).le

theorem one_le_angNorm (hd : 1 ≤ d) (h : HingeOK ϱ t) {β : ℝ} (hβ : 0 ≤ β) :
    1 ≤ angNorm ϱ d t u β := by
  have := sphereUnif_isProbabilityMeasure hd
  have h1 := integral_mono (μ := sphereUnif d) (integrable_const (1 : ℝ))
    ((BM_angWeight (u := u) h β).integrable _) (fun θ => one_le_angWeight h hβ θ)
  rw [integral_const, probReal_univ, one_smul] at h1
  exact h1

/-- Integration against the angular law. -/
theorem integral_angLaw (h : HingeOK ϱ t) (β : ℝ) (g : Sph d → ℝ) :
    ∫ θ, g θ ∂(angLaw ϱ d t β u) =
      (∫ θ, g θ * angWeight ϱ d t β u θ ∂(sphereUnif d)) / angNorm ϱ d t u β := by
  have hm : Measurable (fun θ : Sph d => ENNReal.ofReal
      (angWeight ϱ d t β u θ / ∫ θ', angWeight ϱ d t β u θ' ∂sphereUnif d)) :=
    ((continuous_angWeight h β).measurable.div_const _).ennreal_ofReal
  unfold angLaw
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun θ => ENNReal.ofReal_lt_top) g, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  show (ENNReal.ofReal (angWeight ϱ d t β u θ / angNorm ϱ d t u β)).toReal • g θ =
    g θ * angWeight ϱ d t β u θ / angNorm ϱ d t u β
  rw [ENNReal.toReal_ofReal (div_nonneg (angWeight_pos β θ).le (angNorm_nonneg β)), smul_eq_mul]
  ring

theorem angLaw_isProbabilityMeasure (hd : 1 ≤ d) (h : HingeOK ϱ t) {β : ℝ} (hβ : 0 ≤ β) :
    IsProbabilityMeasure (angLaw ϱ d t β u) := by
  have := sphereUnif_isProbabilityMeasure hd
  have hA : 0 < angNorm ϱ d t u β := lt_of_lt_of_le one_pos (one_le_angNorm hd h hβ)
  constructor
  unfold angLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (((BM_angWeight (u := u) h β).integrable _).div_const _)
      (ae_of_all _ fun θ => div_nonneg (angWeight_pos β θ).le (integral_nonneg fun θ' =>
        (angWeight_pos β θ').le)), integral_div]
  show ENNReal.ofReal (angNorm ϱ d t u β / angNorm ϱ d t u β) = 1
  rw [div_self hA.ne', ENNReal.ofReal_one]

theorem measurable_smul_const_sphere (r : ℝ) :
    Measurable (fun θ : Sph d => r • (θ : Point d)) := by
  have h : Continuous (fun θ : Sph d => r • (θ : Point d)) :=
    continuous_subtype_val.const_smul r
  exact h.measurable

/-- Integration against the angular law carried by the sphere of radius `r`. -/
theorem integral_scaledAngLaw {F : Point d → ℝ} (hF : Measurable F) (β r : ℝ) :
    ∫ x, F x ∂(scaledAngLaw ϱ d t β r u) =
      ∫ θ : Sph d, F (r • (θ : Point d)) ∂(angLaw ϱ d t β u) := by
  unfold scaledAngLaw
  exact integral_map (measurable_smul_const_sphere r).aemeasurable hF.aestronglyMeasurable

theorem scaledAngLaw_isProbabilityMeasure (hd : 1 ≤ d) (h : HingeOK ϱ t) {β : ℝ} (hβ : 0 ≤ β)
    (r : ℝ) : IsProbabilityMeasure (scaledAngLaw ϱ d t β r u) := by
  have := angLaw_isProbabilityMeasure (u := u) hd h hβ
  unfold scaledAngLaw
  exact Measure.isProbabilityMeasure_map (measurable_smul_const_sphere r).aemeasurable

/-- The normalizer of the angular law is the one-dimensional integral `Z_β` of Lemma 8.6. -/
theorem angNorm_eq_angZ (hd : 2 ≤ d) (h : HingeOK ϱ t)
    (hmap : (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s))) (β : ℝ) :
    angNorm ϱ d t u β = angZ ϱ d t β := by
  have hF : BM (fun x : Point d => Real.exp (β * hinge ϱ t (lat d u x))) := by
    refine ⟨Real.measurable_exp.comp ((h.cont.measurable.comp (measurable_lat d u)).const_mul β),
      Real.exp (|β| * (4 * t ^ 2)), fun x => ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    calc β * hinge ϱ t (lat d u x) ≤ |β| * hinge ϱ t (lat d u x) :=
          mul_le_mul_of_nonneg_right (le_abs_self β) (h.range _).1
      _ ≤ |β| * (4 * t ^ 2) := mul_le_mul_of_nonneg_left (h.range _).2 (abs_nonneg β)
  have h1 : ∫ x, Real.exp (β * hinge ϱ t (lat d u x)) ∂(gamma0 d) = angNorm ϱ d t u β := by
    refine integral_gamma0_of_sphMean_const (by omega) hF fun r hr => ?_
    unfold sphMean angNorm
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    show Real.exp (β * hinge ϱ t (lat d u (r • (θ : Point d)))) = angWeight ϱ d t β u θ
    rw [lat_smul u _ hr, lat_eq, norm_eq_of_mem_sphere θ, div_one]
    rfl
  have h2 := integral_comp_lat hmap (latDensity_nonneg hd)
    (f := fun s => Real.exp (β * hinge ϱ t s))
    (Real.measurable_exp.comp (h.cont.measurable.const_mul β))
  rw [← h1, h2]
  rfl

end Angular

end

section

/-! ### Integrals over the sphere depending on a parameter -/

section SphereIntegrals

variable {d : ℕ}

theorem BM.slice {Φ : ℝ → Sph d → ℝ} (hΦ : BM (fun p : ℝ × Sph d => Φ p.1 p.2)) (r : ℝ) :
    BM (Φ r) := by
  obtain ⟨C, hC⟩ := hΦ.bdd
  exact ⟨hΦ.meas.comp measurable_prodMk_left, C, fun θ => hC (r, θ)⟩

theorem BM.sphInt (hd : 1 ≤ d) {Φ : ℝ → Sph d → ℝ} (hΦ : BM (fun p : ℝ × Sph d => Φ p.1 p.2)) :
    BM (fun r => ∫ θ, Φ r θ ∂(sphereUnif d)) := by
  have := sphereUnif_isProbabilityMeasure hd
  obtain ⟨C, hC⟩ := hΦ.bdd
  have hsm : StronglyMeasurable (Function.uncurry Φ) := hΦ.meas.stronglyMeasurable
  refine ⟨hsm.integral_prod_right.measurable, C, fun r => ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := sphereUnif d) (f := Φ r) (C := C)
    (ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hC (r, θ))
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

theorem hasDerivAt_sphInt (hd : 1 ≤ d) {Φ Φ' : ℝ → Sph d → ℝ}
    (hΦ : BM (fun p : ℝ × Sph d => Φ p.1 p.2)) (hΦ' : BM (fun p : ℝ × Sph d => Φ' p.1 p.2))
    (hderiv : ∀ r θ, HasDerivAt (fun r => Φ r θ) (Φ' r θ) r) (r : ℝ) :
    HasDerivAt (fun r => ∫ θ, Φ r θ ∂(sphereUnif d)) (∫ θ, Φ' r θ ∂(sphereUnif d)) r := by
  have := sphereUnif_isProbabilityMeasure hd
  obtain ⟨C, hC⟩ := hΦ'.bdd
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sphereUnif d) (F := Φ)
    (F' := Φ') (bound := fun _ => C) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun r => (hΦ.slice r).meas.aestronglyMeasurable)
    ((hΦ.slice r).integrable _) (hΦ'.slice r).meas.aestronglyMeasurable
    (ae_of_all _ fun θ r _ => by rw [Real.norm_eq_abs]; exact hC (r, θ))
    (integrable_const C) (ae_of_all _ fun θ r _ => hderiv r θ)).2

theorem continuous_sphInt (hd : 1 ≤ d) {Ψ : ℝ → Sph d → ℝ}
    (hΨ : BM (fun p : ℝ × Sph d => Ψ p.1 p.2)) (hc : ∀ θ, Continuous (fun r => Ψ r θ)) :
    Continuous (fun r => ∫ θ, Ψ r θ ∂(sphereUnif d)) := by
  have := sphereUnif_isProbabilityMeasure hd
  obtain ⟨C, hC⟩ := hΨ.bdd
  exact continuous_of_dominated (fun r => (hΨ.slice r).meas.aestronglyMeasurable)
    (fun r => ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hC (r, θ)) (integrable_const C)
    (ae_of_all _ hc)

end SphereIntegrals

/-! ### The radial profile `β(r) = χ(r/√d)` -/

section Profile

variable {χ : ℝ → ℝ}

theorem chi_eq_zero (hχ : IsRadialCutoff χ) {s : ℝ} (hs : s ∉ Set.Ioo (1 / 2 : ℝ) (6 / 5)) :
    χ s = 0 := by
  by_contra h
  exact hs (hχ.support (subset_tsupport χ h))

theorem deriv_chi_eq_zero (hχ : IsRadialCutoff χ) {s : ℝ}
    (hs : s ∉ Set.Ioo (1 / 2 : ℝ) (6 / 5)) : deriv χ s = 0 :=
  deriv_of_notMem_tsupport fun h => hs (hχ.support h)

theorem exists_deriv_chi_bound (hχ : IsRadialCutoff χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r, |deriv χ r| ≤ K := by
  have hc : Continuous (deriv χ) := hχ.smooth.continuous_deriv (by simp)
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 6 / 5)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun r => ?_⟩
  by_cases hr : r ∈ Set.Ioo (1 / 2 : ℝ) (6 / 5)
  · have h := hK r ⟨hr.1.le, hr.2.le⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · rw [deriv_chi_eq_zero hχ hr, abs_zero]
    exact le_max_right _ _

/-- The strength of the angular law on the sphere of radius `r`. -/
noncomputable def bet (χ : ℝ → ℝ) (d : ℕ) (r : ℝ) : ℝ := χ (r / Real.sqrt d)

/-- The derivative of `bet`. -/
noncomputable def bet' (χ : ℝ → ℝ) (d : ℕ) (r : ℝ) : ℝ := deriv χ (r / Real.sqrt d) / Real.sqrt d

variable {d : ℕ}

theorem bet_nonneg (hχ : IsRadialCutoff χ) (r : ℝ) : 0 ≤ bet χ d r := (hχ.range _).1

theorem bet_le_one (hχ : IsRadialCutoff χ) (r : ℝ) : bet χ d r ≤ 1 := (hχ.range _).2

theorem bet_zero (hχ : IsRadialCutoff χ) : bet χ d 0 = 0 := by
  unfold bet
  rw [zero_div]
  exact chi_eq_zero hχ (by norm_num [Set.mem_Ioo])

theorem bet'_zero (hχ : IsRadialCutoff χ) : bet' χ d 0 = 0 := by
  unfold bet'
  rw [zero_div, deriv_chi_eq_zero hχ (by norm_num [Set.mem_Ioo]), zero_div]

theorem hasDerivAt_bet (hχ : IsRadialCutoff χ) (r : ℝ) :
    HasDerivAt (bet χ d) (bet' χ d r) r := by
  have h1 : HasDerivAt χ (deriv χ (r / Real.sqrt d)) (r / Real.sqrt d) :=
    ((hχ.smooth.differentiable (by simp)) _).hasDerivAt
  have h2 : HasDerivAt (fun r : ℝ => r / Real.sqrt d) (1 / Real.sqrt d) r :=
    (hasDerivAt_id r).div_const _
  have h3 := HasDerivAt.comp r h1 h2
  have h4 : HasDerivAt (fun r : ℝ => χ (r / Real.sqrt d))
      (deriv χ (r / Real.sqrt d) * (1 / Real.sqrt d)) r := h3
  unfold bet'
  rw [div_eq_mul_one_div]
  exact h4

theorem continuous_bet (hχ : IsRadialCutoff χ) : Continuous (bet χ d) :=
  hχ.smooth.continuous.comp (continuous_id.div_const _)

theorem continuous_bet' (hχ : IsRadialCutoff χ) : Continuous (bet' χ d) :=
  ((hχ.smooth.continuous_deriv (by simp)).comp (continuous_id.div_const _)).div_const _

theorem bet'_ne_zero (hχ : IsRadialCutoff χ) {r : ℝ} (h : bet' χ d r ≠ 0) :
    r / Real.sqrt d ∈ Set.Ioo (1 / 2 : ℝ) (6 / 5) := by
  by_contra hr
  apply h
  unfold bet'
  rw [deriv_chi_eq_zero hχ hr, zero_div]

theorem bet'_sq_le {K : ℝ} (hK : ∀ r, |deriv χ r| ≤ K) (hd : 1 ≤ d)
    (r : ℝ) : bet' χ d r ^ 2 ≤ K ^ 2 / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold bet'
  rw [div_pow, Real.sq_sqrt hd'.le]
  have h1 : deriv χ (r / Real.sqrt d) ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hK _) 2
  exact div_le_div_of_nonneg_right h1 hd'.le

theorem BM_bet' (hχ : IsRadialCutoff χ) : BM (bet' χ d) := by
  obtain ⟨K, hK0, hK⟩ := exists_deriv_chi_bound hχ
  refine ⟨(continuous_bet' hχ).measurable, K / Real.sqrt d, fun r => ?_⟩
  unfold bet'
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (hK _) (Real.sqrt_nonneg _)

end Profile

/-! ### The conditional laws on the spheres and the radial functions -/

section Radial

variable (ϱ χ : ℝ → ℝ) (d : ℕ) (t : ℝ) (u : Point d)

/-- The weight `W(r, θ) = exp(β(r) h(θ))`. -/
noncomputable def Wt (r : ℝ) (θ : Sph d) : ℝ := angWeight ϱ d t (bet χ d r) u θ

/-- The normalizer `A(r) = ∫ W(r, θ) ω(dθ)`. -/
noncomputable def Aint (r : ℝ) : ℝ := angNorm ϱ d t u (bet χ d r)

/-- `N_F(r) = ∫ F(rθ) W(r, θ) ω(dθ)`. -/
noncomputable def Nint (F : Point d → ℝ) (r : ℝ) : ℝ :=
  ∫ θ : Sph d, F (r • (θ : Point d)) * Wt ϱ χ d t u r θ ∂(sphereUnif d)

/-- The conditional law `σ_r` on the sphere of radius `r`. -/
noncomputable def sig (r : ℝ) : Measure (Point d) := scaledAngLaw ϱ d t (bet χ d r) r u

/-- The conditional expectation `(K F)(r) = ∫ F dσ_r`. -/
noncomputable def Kint (F : Point d → ℝ) (r : ℝ) : ℝ := ∫ x, F x ∂(sig ϱ χ d t u r)

variable {ϱ χ d t u}

theorem Wt_pos (r : ℝ) (θ : Sph d) : 0 < Wt ϱ χ d t u r θ := angWeight_pos _ _

theorem BM_Wt (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ) :
    BM (fun p : ℝ × Sph d => Wt ϱ χ d t u p.1 p.2) := by
  refine ⟨?_, Real.exp (4 * t ^ 2), fun p => ?_⟩
  · have hc : Continuous (fun p : ℝ × Sph d => Real.exp (bet χ d p.1 * hS ϱ d t u p.2)) :=
      Real.continuous_exp.comp (((continuous_bet hχ).comp continuous_fst).mul
        ((continuous_hS h).comp continuous_snd))
    exact hc.measurable
  · rw [abs_of_pos (Wt_pos _ _)]
    have h1 := angWeight_le (u := u) h (bet χ d p.1) p.2
    rw [abs_of_nonneg (bet_nonneg hχ _)] at h1
    exact h1.trans (Real.exp_le_exp.mpr
      (mul_le_of_le_one_left (by positivity) (bet_le_one hχ _)))

theorem one_le_Aint (hd : 1 ≤ d) (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ) (r : ℝ) :
    1 ≤ Aint ϱ χ d t u r := one_le_angNorm hd h (bet_nonneg hχ r)

theorem Aint_pos (hd : 1 ≤ d) (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ) (r : ℝ) :
    0 < Aint ϱ χ d t u r := lt_of_lt_of_le one_pos (one_le_Aint hd h hχ r)

theorem BM_Aint (hd : 1 ≤ d) (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ) :
    BM (Aint ϱ χ d t u) := BM.sphInt hd (BM_Wt h hχ)

theorem BM_smul {F : Point d → ℝ} (hF : BM F) :
    BM (fun p : ℝ × Sph d => F (p.1 • (p.2 : Point d))) :=
  hF.comp_measurable measurable_smul_sphere

theorem BM_Nint (hd : 1 ≤ d) (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ) {F : Point d → ℝ}
    (hF : BM F) : BM (Nint ϱ χ d t u F) :=
  BM.sphInt hd ((BM_smul hF).mul (BM_Wt h hχ))

theorem Kint_eq_angLaw {F : Point d → ℝ} (hF : Measurable F) (r : ℝ) :
    Kint ϱ χ d t u F r = ∫ θ : Sph d, F (r • (θ : Point d)) ∂(angLaw ϱ d t (bet χ d r) u) :=
  integral_scaledAngLaw hF _ _

theorem integral_angLaw_bet (h : HingeOK ϱ t) (r : ℝ) (g : Sph d → ℝ) :
    ∫ θ, g θ ∂(angLaw ϱ d t (bet χ d r) u) =
      (∫ θ, g θ * Wt ϱ χ d t u r θ ∂(sphereUnif d)) / Aint ϱ χ d t u r :=
  integral_angLaw h _ g

theorem Kint_eq (h : HingeOK ϱ t) {F : Point d → ℝ} (hF : Measurable F) (r : ℝ) :
    Kint ϱ χ d t u F r = Nint ϱ χ d t u F r / Aint ϱ χ d t u r := by
  rw [Kint_eq_angLaw hF, integral_angLaw_bet h]
  rfl

theorem BM_Kint (hd : 1 ≤ d) (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ) {F : Point d → ℝ}
    (hF : BM F) : BM (Kint ϱ χ d t u F) := by
  obtain ⟨C, hC⟩ := (BM_Nint (u := u) hd h hχ hF).bdd
  have e : Kint ϱ χ d t u F = fun r => Nint ϱ χ d t u F r / Aint ϱ χ d t u r :=
    funext (Kint_eq h hF.meas)
  rw [e]
  refine ⟨(BM_Nint hd h hχ hF).meas.div (BM_Aint hd h hχ).meas, C, fun r => ?_⟩
  have hA := one_le_Aint (u := u) hd h hχ r
  rw [abs_div, abs_of_pos (by linarith : 0 < Aint ϱ χ d t u r)]
  exact (div_le_self (abs_nonneg _) hA).trans (hC r)

theorem sig_isProbabilityMeasure (hd : 1 ≤ d) (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ) (r : ℝ) :
    IsProbabilityMeasure (sig ϱ χ d t u r) :=
  scaledAngLaw_isProbabilityMeasure hd h (bet_nonneg hχ r) r

/-! ### Derivatives in the radius -/

theorem hasDerivAt_Wt (hχ : IsRadialCutoff χ) (r : ℝ) (θ : Sph d) :
    HasDerivAt (fun r => Wt ϱ χ d t u r θ)
      (Wt ϱ χ d t u r θ * (bet' χ d r * hS ϱ d t u θ)) r := by
  have h1 : HasDerivAt (fun r => bet χ d r * hS ϱ d t u θ) (bet' χ d r * hS ϱ d t u θ) r :=
    (hasDerivAt_bet hχ r).mul_const _
  exact h1.exp

theorem continuous_Wt (hχ : IsRadialCutoff χ) (θ : Sph d) :
    Continuous (fun r => Wt ϱ χ d t u r θ) :=
  continuous_iff_continuousAt.mpr fun r => (hasDerivAt_Wt hχ r θ).continuousAt

theorem BM_Wt' (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ) :
    BM (fun p : ℝ × Sph d => Wt ϱ χ d t u p.1 p.2 * (bet' χ d p.1 * hS ϱ d t u p.2)) :=
  (BM_Wt h hχ).mul (((BM_bet' hχ).comp_measurable measurable_fst).mul
    ((BM_hS h).comp_measurable measurable_snd))

theorem hasDerivAt_Aint (hd : 1 ≤ d) (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ) (r : ℝ) :
    HasDerivAt (Aint ϱ χ d t u)
      (∫ θ, Wt ϱ χ d t u r θ * (bet' χ d r * hS ϱ d t u θ) ∂(sphereUnif d)) r :=
  hasDerivAt_sphInt hd (BM_Wt h hχ) (BM_Wt' h hχ) (fun r θ => hasDerivAt_Wt hχ r θ) r

theorem continuous_Aint (hd : 1 ≤ d) (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ) :
    Continuous (Aint ϱ χ d t u) :=
  continuous_iff_continuousAt.mpr fun r => (hasDerivAt_Aint hd h hχ r).continuousAt

theorem continuous_Aint' (hd : 1 ≤ d) (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ) :
    Continuous (fun r => ∫ θ, Wt ϱ χ d t u r θ * (bet' χ d r * hS ϱ d t u θ) ∂(sphereUnif d)) :=
  continuous_sphInt hd (BM_Wt' h hχ) fun θ =>
    (continuous_Wt hχ θ).mul ((continuous_bet' hχ).mul continuous_const)

variable {f : Point d → ℝ}

theorem hasDerivAt_comp_smul (hf : Differentiable ℝ f) (r : ℝ) (θ : Point d) :
    HasDerivAt (fun r : ℝ => f (r • θ)) (fderiv ℝ f (r • θ) θ) r := by
  have h1 : HasDerivAt (fun r : ℝ => r • θ) θ r := by
    simpa using (hasDerivAt_id r).smul_const θ
  have h2 : HasFDerivAt f (fderiv ℝ f (r • θ)) (r • θ) := (hf _).hasFDerivAt
  have h3 := HasFDerivAt.comp_hasDerivAt r h2 h1
  exact h3

theorem BM_DS (hf : ContDiff ℝ 1 f) {G : ℝ} (hG : ∀ x, ‖fderiv ℝ f x‖ ≤ G) :
    BM (fun p : ℝ × Sph d => fderiv ℝ f (p.1 • (p.2 : Point d)) (p.2 : Point d)) := by
  refine ⟨?_, G, fun p => ?_⟩
  · have hc : Continuous
        (fun p : ℝ × Sph d => fderiv ℝ f (p.1 • (p.2 : Point d)) (p.2 : Point d)) :=
      ((hf.continuous_fderiv one_ne_zero).comp
        (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).clm_apply
          (continuous_subtype_val.comp continuous_snd)
    exact hc.measurable
  · calc |fderiv ℝ f (p.1 • (p.2 : Point d)) (p.2 : Point d)|
        = ‖fderiv ℝ f (p.1 • (p.2 : Point d)) (p.2 : Point d)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ f (p.1 • (p.2 : Point d))‖ * ‖(p.2 : Point d)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ G * 1 := by
          rw [norm_eq_of_mem_sphere p.2]
          exact mul_le_mul_of_nonneg_right (hG _) zero_le_one
      _ = G := mul_one G

/-- The derivative of `N_{f²}`. -/
noncomputable def Nder (ϱ χ : ℝ → ℝ) (d : ℕ) (t : ℝ) (u : Point d) (f : Point d → ℝ) (r : ℝ) :
    ℝ :=
  ∫ θ : Sph d, (2 * f (r • (θ : Point d)) * fderiv ℝ f (r • (θ : Point d)) (θ : Point d) *
      Wt ϱ χ d t u r θ +
    f (r • (θ : Point d)) ^ 2 * (Wt ϱ χ d t u r θ * (bet' χ d r * hS ϱ d t u θ)))
    ∂(sphereUnif d)

theorem BM_Nder_integrand (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ) (hf : ContDiff ℝ 1 f)
    (hfb : BM f) {G : ℝ} (hG : ∀ x, ‖fderiv ℝ f x‖ ≤ G) :
    BM (fun p : ℝ × Sph d =>
      2 * f (p.1 • (p.2 : Point d)) * fderiv ℝ f (p.1 • (p.2 : Point d)) (p.2 : Point d) *
        Wt ϱ χ d t u p.1 p.2 +
      f (p.1 • (p.2 : Point d)) ^ 2 *
        (Wt ϱ χ d t u p.1 p.2 * (bet' χ d p.1 * hS ϱ d t u p.2))) :=
  ((((BM_smul hfb).const_mul 2).mul (BM_DS hf hG)).mul (BM_Wt h hχ)).add
    ((BM_smul hfb.sq).mul (BM_Wt' h hχ))

theorem hasDerivAt_Nint_sq (hd : 1 ≤ d) (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ)
    (hf : ContDiff ℝ 1 f) (hfb : BM f) {G : ℝ} (hG : ∀ x, ‖fderiv ℝ f x‖ ≤ G) (r : ℝ) :
    HasDerivAt (Nint ϱ χ d t u (fun x => f x ^ 2)) (Nder ϱ χ d t u f r) r := by
  refine hasDerivAt_sphInt hd
    (Φ := fun r (θ : Sph d) => f (r • (θ : Point d)) ^ 2 * Wt ϱ χ d t u r θ)
    (Φ' := fun r (θ : Sph d) =>
      2 * f (r • (θ : Point d)) * fderiv ℝ f (r • (θ : Point d)) (θ : Point d) *
        Wt ϱ χ d t u r θ +
      f (r • (θ : Point d)) ^ 2 * (Wt ϱ χ d t u r θ * (bet' χ d r * hS ϱ d t u θ)))
    ((BM_smul hfb.sq).mul (BM_Wt h hχ)) (BM_Nder_integrand h hχ hf hfb hG) (fun r θ => ?_) r
  have h1 := ((hasDerivAt_comp_smul (hf.differentiable one_ne_zero) r (θ : Point d)).pow 2).mul
    (hasDerivAt_Wt (ϱ := ϱ) (t := t) (u := u) hχ r θ)
  refine h1.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]

theorem continuous_Nint_sq (hd : 1 ≤ d) (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ)
    (hf : ContDiff ℝ 1 f) (hfb : BM f) {G : ℝ} (hG : ∀ x, ‖fderiv ℝ f x‖ ≤ G) :
    Continuous (Nint ϱ χ d t u (fun x => f x ^ 2)) :=
  continuous_iff_continuousAt.mpr fun r => (hasDerivAt_Nint_sq hd h hχ hf hfb hG r).continuousAt

theorem continuous_Nder (hd : 1 ≤ d) (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ)
    (hf : ContDiff ℝ 1 f) (hfb : BM f) {G : ℝ} (hG : ∀ x, ‖fderiv ℝ f x‖ ≤ G) :
    Continuous (Nder ϱ χ d t u f) := by
  refine continuous_sphInt hd
    (Ψ := fun r (θ : Sph d) =>
      2 * f (r • (θ : Point d)) * fderiv ℝ f (r • (θ : Point d)) (θ : Point d) *
        Wt ϱ χ d t u r θ +
      f (r • (θ : Point d)) ^ 2 * (Wt ϱ χ d t u r θ * (bet' χ d r * hS ϱ d t u θ)))
    (BM_Nder_integrand h hχ hf hfb hG) fun θ => ?_
  have c1 : Continuous (fun r : ℝ => f (r • (θ : Point d))) :=
    hf.continuous.comp (continuous_id.smul continuous_const)
  have c2 : Continuous (fun r : ℝ => fderiv ℝ f (r • (θ : Point d)) (θ : Point d)) :=
    ((hf.continuous_fderiv one_ne_zero).comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const
  exact (((continuous_const.mul c1).mul c2).mul (continuous_Wt hχ θ)).add
    ((c1.pow 2).mul ((continuous_Wt hχ θ).mul ((continuous_bet' hχ).mul continuous_const)))

end Radial

end

section

/-! ### The radial function `M(r) = ∫ f² dσ_r` and the two-scale estimate -/

section TwoScale

variable {ϱ χ : ℝ → ℝ} {d : ℕ} {t : ℝ} {u : Point d} {f : Point d → ℝ}

theorem hasDerivAt_M (hd : 1 ≤ d) (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ)
    (hf : ContDiff ℝ 1 f) (hfb : BM f) {G : ℝ} (hG : ∀ x, ‖fderiv ℝ f x‖ ≤ G) (r : ℝ) :
    HasDerivAt (Kint ϱ χ d t u (fun x => f x ^ 2))
      ((Nder ϱ χ d t u f r * Aint ϱ χ d t u r - Nint ϱ χ d t u (fun x => f x ^ 2) r *
        ∫ θ, Wt ϱ χ d t u r θ * (bet' χ d r * hS ϱ d t u θ) ∂(sphereUnif d)) /
          Aint ϱ χ d t u r ^ 2) r := by
  have e : Kint ϱ χ d t u (fun x => f x ^ 2) =
      fun r => Nint ϱ χ d t u (fun x => f x ^ 2) r / Aint ϱ χ d t u r :=
    funext (Kint_eq h hfb.sq.meas)
  rw [e]
  exact (hasDerivAt_Nint_sq hd h hχ hf hfb hG r).fun_div (hasDerivAt_Aint hd h hχ r)
    (Aint_pos hd h hχ r).ne'

theorem contDiff_M (hd : 1 ≤ d) (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ)
    (hf : ContDiff ℝ 1 f) (hfb : BM f) {G : ℝ} (hG : ∀ x, ‖fderiv ℝ f x‖ ≤ G) :
    ContDiff ℝ 1 (Kint ϱ χ d t u (fun x => f x ^ 2)) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r => (hasDerivAt_M hd h hχ hf hfb hG r).differentiableAt, ?_⟩
  have e : deriv (Kint ϱ χ d t u (fun x => f x ^ 2)) = fun r =>
      (Nder ϱ χ d t u f r * Aint ϱ χ d t u r - Nint ϱ χ d t u (fun x => f x ^ 2) r *
        ∫ θ, Wt ϱ χ d t u r θ * (bet' χ d r * hS ϱ d t u θ) ∂(sphereUnif d)) /
          Aint ϱ χ d t u r ^ 2 :=
    funext fun r => (hasDerivAt_M hd h hχ hf hfb hG r).deriv
  rw [e]
  exact (((continuous_Nder hd h hχ hf hfb hG).mul (continuous_Aint hd h hχ)).sub
    ((continuous_Nint_sq hd h hχ hf hfb hG).mul (continuous_Aint' hd h hχ))).div
      ((continuous_Aint hd h hχ).pow 2) (fun r => pow_ne_zero 2 (Aint_pos hd h hχ r).ne')

theorem exists_deriv_M_bound (hd : 1 ≤ d) (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ)
    (hf : ContDiff ℝ 1 f) (hfb : BM f) {G : ℝ} (hG : ∀ x, ‖fderiv ℝ f x‖ ≤ G) :
    ∃ K : ℝ, ∀ r, |deriv (Kint ϱ χ d t u (fun x => f x ^ 2)) r| ≤ K := by
  obtain ⟨K1, hK1⟩ := (BM.sphInt hd
    (Φ := fun r (θ : Sph d) =>
      2 * f (r • (θ : Point d)) * fderiv ℝ f (r • (θ : Point d)) (θ : Point d) *
        Wt ϱ χ d t u r θ +
      f (r • (θ : Point d)) ^ 2 * (Wt ϱ χ d t u r θ * (bet' χ d r * hS ϱ d t u θ)))
    (BM_Nder_integrand h hχ hf hfb hG)).bdd
  obtain ⟨K2, hK2⟩ := (BM.sphInt hd
    (Φ := fun r (θ : Sph d) => Wt ϱ χ d t u r θ * (bet' χ d r * hS ϱ d t u θ))
    (BM_Wt' h hχ)).bdd
  obtain ⟨K3, hK3⟩ := (BM_Nint (u := u) hd h hχ hfb.sq).bdd
  obtain ⟨K4, hK4⟩ := (BM_Aint (u := u) hd h hχ).bdd
  refine ⟨K1 * K4 + K3 * K2, fun r => ?_⟩
  rw [(hasDerivAt_M hd h hχ hf hfb hG r).deriv]
  have hA := one_le_Aint (u := u) hd h hχ r
  have hA2 : 1 ≤ Aint ϱ χ d t u r ^ 2 := one_le_pow₀ hA
  rw [abs_div, abs_of_pos (pow_pos (Aint_pos hd h hχ r) 2)]
  refine (div_le_self (abs_nonneg _) hA2).trans ?_
  have h1 : |Nder ϱ χ d t u f r * Aint ϱ χ d t u r| ≤ K1 * K4 := by
    rw [abs_mul]
    exact mul_le_mul (hK1 r) (hK4 r) (abs_nonneg _) ((abs_nonneg _).trans (hK1 r))
  have h2 : |Nint ϱ χ d t u (fun x => f x ^ 2) r *
      ∫ θ, Wt ϱ χ d t u r θ * (bet' χ d r * hS ϱ d t u θ) ∂(sphereUnif d)| ≤ K3 * K2 := by
    rw [abs_mul]
    exact mul_le_mul (hK3 r) (hK2 r) (abs_nonneg _) ((abs_nonneg _).trans (hK3 r))
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- The derivative of `M` in terms of the angular law on the sphere of radius `r`. -/
theorem deriv_M_eq (hd : 1 ≤ d) (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ)
    (hf : ContDiff ℝ 1 f) (hfb : BM f) {G : ℝ} (hG : ∀ x, ‖fderiv ℝ f x‖ ≤ G) (r : ℝ) :
    deriv (Kint ϱ χ d t u (fun x => f x ^ 2)) r =
      2 * ∫ θ : Sph d, f (r • (θ : Point d)) * fderiv ℝ f (r • (θ : Point d)) (θ : Point d)
          ∂(angLaw ϱ d t (bet χ d r) u) +
        bet' χ d r *
          (∫ θ : Sph d, f (r • (θ : Point d)) ^ 2 * hS ϱ d t u θ ∂(angLaw ϱ d t (bet χ d r) u) -
            (∫ θ : Sph d, f (r • (θ : Point d)) ^ 2 ∂(angLaw ϱ d t (bet χ d r) u)) *
              ∫ θ : Sph d, hS ϱ d t u θ ∂(angLaw ϱ d t (bet χ d r) u)) := by
  have := sphereUnif_isProbabilityMeasure hd
  have hA := (Aint_pos (u := u) hd h hχ r).ne'
  have b1 : BM (fun θ : Sph d => f (r • (θ : Point d)) *
      fderiv ℝ f (r • (θ : Point d)) (θ : Point d) * Wt ϱ χ d t u r θ) :=
    BM.slice (Φ := fun r (θ : Sph d) => f (r • (θ : Point d)) *
      fderiv ℝ f (r • (θ : Point d)) (θ : Point d) * Wt ϱ χ d t u r θ)
      (((BM_smul hfb).mul (BM_DS hf hG)).mul (BM_Wt h hχ)) r
  have b2 : BM (fun θ : Sph d => f (r • (θ : Point d)) ^ 2 * hS ϱ d t u θ * Wt ϱ χ d t u r θ) :=
    BM.slice (Φ := fun r (θ : Sph d) => f (r • (θ : Point d)) ^ 2 * hS ϱ d t u θ *
      Wt ϱ χ d t u r θ)
      (((BM_smul hfb.sq).mul ((BM_hS h).comp_measurable measurable_snd)).mul (BM_Wt h hχ)) r
  have e1 : Nder ϱ χ d t u f r =
      2 * (∫ θ : Sph d, f (r • (θ : Point d)) * fderiv ℝ f (r • (θ : Point d)) (θ : Point d) *
        Wt ϱ χ d t u r θ ∂(sphereUnif d)) +
      bet' χ d r * ∫ θ : Sph d, f (r • (θ : Point d)) ^ 2 * hS ϱ d t u θ * Wt ϱ χ d t u r θ
        ∂(sphereUnif d) := by
    unfold Nder
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((b1.const_mul 2).integrable _) ((b2.const_mul _).integrable _)]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    ring
  have e2 : (∫ θ, Wt ϱ χ d t u r θ * (bet' χ d r * hS ϱ d t u θ) ∂(sphereUnif d)) =
      bet' χ d r * ∫ θ, hS ϱ d t u θ * Wt ϱ χ d t u r θ ∂(sphereUnif d) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    ring
  have e3 : Nint ϱ χ d t u (fun x => f x ^ 2) r =
      ∫ θ : Sph d, f (r • (θ : Point d)) ^ 2 * Wt ϱ χ d t u r θ ∂(sphereUnif d) := rfl
  rw [(hasDerivAt_M hd h hχ hf hfb hG r).deriv, integral_angLaw_bet h, integral_angLaw_bet h,
    integral_angLaw_bet h, integral_angLaw_bet h, e1, e2, e3]
  field_simp
  ring

theorem BM_fS (hfb : BM f) (r : ℝ) : BM (fun θ : Sph d => f (r • (θ : Point d))) :=
  BM.slice (Φ := fun r (θ : Sph d) => f (r • (θ : Point d))) (BM_smul hfb) r

/-- The two-scale estimate for the derivative of `M`. -/
theorem deriv_M_sq_le (hd : 1 ≤ d) (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ)
    (hf : ContDiff ℝ 1 f) (hfb : BM f) {G : ℝ} (hG : ∀ x, ‖fderiv ℝ f x‖ ≤ G) (r : ℝ) :
    deriv (Kint ϱ χ d t u (fun x => f x ^ 2)) r ^ 2 ≤
      4 * Kint ϱ χ d t u (fun x => f x ^ 2) r *
        (2 * ∫ θ : Sph d, fderiv ℝ f (r • (θ : Point d)) (θ : Point d) ^ 2
            ∂(angLaw ϱ d t (bet χ d r) u) +
          8 * t ^ 4 * bet' χ d r ^ 2 *
            (Kint ϱ χ d t u (fun x => f x ^ 2) r - Kint ϱ χ d t u f r ^ 2)) := by
  have := angLaw_isProbabilityMeasure (u := u) hd h (bet_nonneg (d := d) hχ r)
  have bD : BM (fun θ : Sph d => fderiv ℝ f (r • (θ : Point d)) (θ : Point d)) :=
    BM.slice (Φ := fun r (θ : Sph d) => fderiv ℝ f (r • (θ : Point d)) (θ : Point d))
      (BM_DS hf hG) r
  have key := twoScale_core (μ := angLaw ϱ d t (bet χ d r) u) (BM_fS hfb r) bD
    (BM_hS (u := u) h) (τ := 2 * t ^ 2) (abs_hS_sub h) (bet' χ d r)
  rw [deriv_M_eq hd h hχ hf hfb hG, Kint_eq_angLaw hfb.sq.meas, Kint_eq_angLaw hfb.meas]
  calc _ ≤ _ := key
    _ = _ := by ring

/-! ### The radial derivative and the tangential gradient -/

/-- The radial derivative `∂_ρ f(x) = ∇f(x)·x/‖x‖`. -/
noncomputable def radD (f : Point d → ℝ) (x : Point d) : ℝ := ⟪gradient f x, x⟫ / ‖x‖

theorem radD_smul (f : Point d → ℝ) {r : ℝ} (hr : 0 < r) (θ : Sph d) :
    radD f (r • (θ : Point d)) = fderiv ℝ f (r • (θ : Point d)) (θ : Point d) := by
  unfold radD
  rw [fderiv_eq_inner_gradient, real_inner_smul_right, norm_smul_sphere hr.le,
    mul_div_cancel_left₀ _ hr.ne']

theorem measurable_radD (hf : ContDiff ℝ 1 f) : Measurable (radD f) :=
  ((continuous_gradient hf).measurable.inner measurable_id).div measurable_norm

theorem abs_radD_le (f : Point d → ℝ) (x : Point d) : |radD f x| ≤ ‖gradient f x‖ := by
  unfold radD
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    exact abs_real_inner_le_norm _ _

theorem BM_radD_sq (hf : ContDiff ℝ 1 f) {G : ℝ} (hG : ∀ x, ‖gradient f x‖ ≤ G) :
    BM (fun x => radD f x ^ 2) := by
  refine ⟨(measurable_radD hf).pow_const 2, G ^ 2, fun x => ?_⟩
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_radD_le f x).trans (hG x)) 2

theorem norm_tangentGrad_sq (f : Point d → ℝ) (x : Point d) :
    ‖tangentGrad f x‖ ^ 2 = ‖gradient f x‖ ^ 2 - radD f x ^ 2 := by
  unfold tangentGrad radD
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    ring

theorem BM_tangentGrad_sq (hf : ContDiff ℝ 1 f) {G : ℝ} (hG : ∀ x, ‖gradient f x‖ ≤ G) :
    BM (fun x => ‖tangentGrad f x‖ ^ 2) := by
  have e : (fun x => ‖tangentGrad f x‖ ^ 2) = fun x => ‖gradient f x‖ ^ 2 - radD f x ^ 2 :=
    funext (norm_tangentGrad_sq f)
  refine ⟨?_, G ^ 2, fun x => ?_⟩
  · rw [e]
    exact ((continuous_gradient hf).norm.pow 2).measurable.sub ((measurable_radD hf).pow_const 2)
  · rw [abs_of_nonneg (sq_nonneg _), norm_tangentGrad_sq]
    have h1 : ‖gradient f x‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hG x) 2
    nlinarith [sq_nonneg (radD f x)]

theorem deriv_M_sq_le_pos (hd : 1 ≤ d) (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ)
    (hf : ContDiff ℝ 1 f) (hfb : BM f) {G : ℝ} (hG : ∀ x, ‖fderiv ℝ f x‖ ≤ G) {r : ℝ}
    (hr : 0 < r) :
    deriv (Kint ϱ χ d t u (fun x => f x ^ 2)) r ^ 2 ≤
      4 * Kint ϱ χ d t u (fun x => f x ^ 2) r *
        (2 * Kint ϱ χ d t u (fun x => radD f x ^ 2) r +
          8 * t ^ 4 * bet' χ d r ^ 2 *
            (Kint ϱ χ d t u (fun x => f x ^ 2) r - Kint ϱ χ d t u f r ^ 2)) := by
  have key := deriv_M_sq_le (u := u) hd h hχ hf hfb hG r
  have e : Kint ϱ χ d t u (fun x => radD f x ^ 2) r =
      ∫ θ : Sph d, fderiv ℝ f (r • (θ : Point d)) (θ : Point d) ^ 2
        ∂(angLaw ϱ d t (bet χ d r) u) := by
    rw [Kint_eq_angLaw ((measurable_radD hf).pow_const 2)]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    show radD f (r • (θ : Point d)) ^ 2 = _
    rw [radD_smul f hr]
  rw [e]
  exact key

theorem deriv_M_zero (hd : 1 ≤ d) (h : HingeOK ϱ t) (hχ : IsRadialCutoff χ)
    (hf : ContDiff ℝ 1 f) (hfb : BM f) {G : ℝ} (hG : ∀ x, ‖fderiv ℝ f x‖ ≤ G) :
    deriv (Kint ϱ χ d t u (fun x => f x ^ 2)) 0 = 0 := by
  have e : ∫ θ : Sph d, f ((0 : ℝ) • (θ : Point d)) *
      fderiv ℝ f ((0 : ℝ) • (θ : Point d)) (θ : Point d) ∂(angLaw ϱ d t (bet χ d 0) u) = 0 := by
    rw [integral_angLaw_bet h]
    have e2 : ∀ θ : Sph d, f ((0 : ℝ) • (θ : Point d)) *
        fderiv ℝ f ((0 : ℝ) • (θ : Point d)) (θ : Point d) * Wt ϱ χ d t u 0 θ =
        f 0 * fderiv ℝ f 0 (θ : Point d) := by
      intro θ
      have hW : Wt ϱ χ d t u 0 θ = 1 := by
        show Real.exp (bet χ d 0 * hS ϱ d t u θ) = 1
        rw [bet_zero hχ, zero_mul, Real.exp_zero]
      rw [zero_smul, hW, mul_one]
    simp_rw [e2]
    rw [integral_const_mul, integral_sphere_linear hd, mul_zero, zero_div]
  rw [deriv_M_eq hd h hχ hf hfb hG, bet'_zero hχ, zero_mul, add_zero, e, mul_zero]

end TwoScale

end

section

/-! ### Radial functions of class `C¹` -/

section RadialC1

variable {d : ℕ}

/-- The candidate for the derivative of `x ↦ q ‖x‖`. -/
noncomputable def radFD (q : ℝ → ℝ) (x : Point d) : Point d →L[ℝ] ℝ :=
  (deriv q ‖x‖ / ‖x‖) • innerSL ℝ x

theorem norm_radFD_le (q : ℝ → ℝ) (x : Point d) : ‖radFD q x‖ ≤ |deriv q ‖x‖| := by
  unfold radFD
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_norm, innerSL_apply_norm]
  rcases eq_or_ne ‖x‖ 0 with h0 | h0
  · rw [h0, mul_zero]
    exact abs_nonneg _
  · rw [div_mul_cancel₀ _ h0]

theorem hasFDerivAt_radial {q : ℝ → ℝ} (hq : Differentiable ℝ q) (hq0 : deriv q 0 = 0)
    (x : Point d) : HasFDerivAt (fun x : Point d => q ‖x‖) (radFD q x) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · have e0 : radFD q (0 : Point d) = 0 := by
      unfold radFD
      rw [map_zero, smul_zero]
    rw [e0, hasFDerivAt_iff_isLittleO_nhds_zero]
    have h1 : HasDerivAt q 0 0 := by
      have := (hq 0).hasDerivAt
      rwa [hq0] at this
    rw [hasDerivAt_iff_isLittleO_nhds_zero] at h1
    have h2 : Filter.Tendsto (fun x : Point d => ‖x‖) (𝓝 0) (𝓝 0) := by
      have := (continuous_norm (E := Point d)).tendsto 0
      rwa [norm_zero] at this
    have h3 := h1.comp_tendsto h2
    have h4 : (fun h : Point d => q ‖(0 : Point d) + h‖ - q ‖(0 : Point d)‖ -
        (0 : Point d →L[ℝ] ℝ) h) = ((fun h : ℝ => q (0 + h) - q 0 - h • (0 : ℝ)) ∘
          fun x : Point d => ‖x‖) := by
      funext h
      simp
    rw [h4]
    exact Asymptotics.isLittleO_norm_right.mp h3
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn
    have h1 : HasFDerivAt (fun y : Point d => Real.sqrt (‖y‖ ^ 2))
        ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) • (2 • innerSL ℝ x)) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt hn2
    have h2 : HasDerivAt q (deriv q (Real.sqrt (‖x‖ ^ 2))) (Real.sqrt (‖x‖ ^ 2)) :=
      (hq _).hasDerivAt
    have h3 := HasDerivAt.comp_hasFDerivAt x h2 h1
    have e1 : (q ∘ fun y : Point d => Real.sqrt (‖y‖ ^ 2)) = fun y : Point d => q ‖y‖ := by
      funext y
      simp only [Function.comp_apply]
      rw [Real.sqrt_sq (norm_nonneg y)]
    have e2 : deriv q (Real.sqrt (‖x‖ ^ 2)) • ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) •
        (2 • innerSL ℝ x)) = radFD q x := by
      unfold radFD
      rw [Real.sqrt_sq (norm_nonneg x), two_nsmul, ← two_smul ℝ, smul_smul, smul_smul]
      congr 1
      field_simp
    rw [e1, e2] at h3
    exact h3

theorem continuous_radFD {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) (hq0 : deriv q 0 = 0) :
    Continuous (radFD q : Point d → Point d →L[ℝ] ℝ) := by
  have hc : Continuous (deriv q) := hq.continuous_deriv le_rfl
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have e0 : radFD q (0 : Point d) = 0 := by
      unfold radFD
      rw [map_zero, smul_zero]
    unfold ContinuousAt
    rw [e0]
    refine squeeze_zero_norm (fun x => norm_radFD_le q x) ?_
    have h1 : Continuous (fun x : Point d => |deriv q ‖x‖|) := (hc.comp continuous_norm).abs
    have h2 := h1.tendsto 0
    simp only [norm_zero, hq0, abs_zero] at h2
    exact h2
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    unfold radFD
    exact (((hc.comp continuous_norm).continuousAt).div continuous_norm.continuousAt hn).smul
      (innerSL ℝ).continuous.continuousAt

theorem contDiff_radial {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) (hq0 : deriv q 0 = 0) :
    ContDiff ℝ 1 (fun x : Point d => q ‖x‖) := by
  have hd := hasFDerivAt_radial (d := d) (hq.differentiable one_ne_zero) hq0
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (hd x).differentiableAt, ?_⟩
  have e : fderiv ℝ (fun x : Point d => q ‖x‖) = radFD q := funext fun x => (hd x).fderiv
  rw [e]
  exact continuous_radFD hq hq0

theorem norm_gradient_radial_le {q : ℝ → ℝ} (hq : Differentiable ℝ q) (hq0 : deriv q 0 = 0)
    (x : Point d) : ‖gradient (fun x : Point d => q ‖x‖) x‖ ≤ |deriv q ‖x‖| := by
  unfold gradient
  rw [LinearIsometryEquiv.norm_map, (hasFDerivAt_radial hq hq0 x).fderiv]
  exact norm_radFD_le q x

end RadialC1

/-! ### A smooth retraction of the half-line onto `[0, R]` -/

section Retraction

/-- The slope of the retraction: `1` on `(-∞, R]` and `0` on `[R + δ, ∞)`. -/
noncomputable def tauC (R δ s : ℝ) : ℝ := Real.smoothTransition ((R + δ - s) / δ)

/-- The retraction `ρ(r) = ∫_0^r τ`. -/
noncomputable def rho (R δ r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, tauC R δ s

theorem continuous_tauC (R δ : ℝ) : Continuous (tauC R δ) :=
  Real.smoothTransition.continuous.comp ((continuous_const.sub continuous_id).div_const _)

theorem tauC_nonneg (R δ s : ℝ) : 0 ≤ tauC R δ s := Real.smoothTransition.nonneg _

theorem tauC_le_one (R δ s : ℝ) : tauC R δ s ≤ 1 := Real.smoothTransition.le_one _

theorem tauC_eq_one {R δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ R) : tauC R δ s = 1 := by
  unfold tauC
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ hδ]
  linarith

theorem tauC_eq_zero {R δ s : ℝ} (hδ : 0 < δ) (hs : R + δ ≤ s) : tauC R δ s = 0 := by
  unfold tauC
  refine Real.smoothTransition.zero_of_nonpos ?_
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

theorem hasDerivAt_rho (R δ r : ℝ) : HasDerivAt (rho R δ) (tauC R δ r) r :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_tauC R δ).intervalIntegrable _ _)
    ((continuous_tauC R δ).stronglyMeasurableAtFilter _ _) (continuous_tauC R δ).continuousAt

theorem rho_eq_self {R δ r : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hr : r ≤ R) : rho R δ r = r := by
  unfold rho
  have h1 : Set.EqOn (tauC R δ) (fun _ => (1 : ℝ)) (Set.uIcc 0 r) := by
    intro s hs
    refine tauC_eq_one hδ ?_
    rcases Set.mem_uIcc.mp hs with h | h
    · exact h.2.trans hr
    · exact h.2.trans hR.le
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    sub_zero]

theorem contDiff_rho (R δ : ℝ) : ContDiff ℝ 1 (rho R δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r => (hasDerivAt_rho R δ r).differentiableAt, ?_⟩
  have e : deriv (rho R δ) = tauC R δ := funext fun r => (hasDerivAt_rho R δ r).deriv
  rw [e]
  exact continuous_tauC R δ

theorem deriv_comp_rho {q : ℝ → ℝ} (hq : Differentiable ℝ q) (R δ r : ℝ) :
    deriv (fun r => q (rho R δ r)) r = deriv q (rho R δ r) * tauC R δ r := by
  have h := HasDerivAt.comp r (hq (rho R δ r)).hasDerivAt (hasDerivAt_rho R δ r)
  exact h.deriv

/-- Composition of a radial `C¹` function with the retraction. -/
theorem radial_retract {d : ℕ} {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) (hq0 : deriv q 0 = 0) {L : ℝ}
    (hL : ∀ r, |deriv q r| ≤ L) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ContDiff ℝ 1 (fun x : Point d => q (rho R δ ‖x‖)) ∧
    (∀ x : Point d, ‖x‖ ≤ R → q (rho R δ ‖x‖) = q ‖x‖) ∧
    ∀ x : Point d, ‖gradient (fun x : Point d => q (rho R δ ‖x‖)) x‖ ^ 2 ≤
      (if ‖x‖ < R then deriv q ‖x‖ ^ 2 else 0) +
        (if R ≤ ‖x‖ ∧ ‖x‖ < R + δ then L ^ 2 else 0) := by
  have hqd : Differentiable ℝ q := hq.differentiable one_ne_zero
  have hc : ContDiff ℝ 1 (fun r => q (rho R δ r)) := hq.comp (contDiff_rho R δ)
  have h0 : deriv (fun r => q (rho R δ r)) 0 = 0 := by
    rw [deriv_comp_rho hqd, rho_eq_self hR hδ hR.le, hq0, zero_mul]
  refine ⟨contDiff_radial hc h0, fun x hx => by rw [rho_eq_self hR hδ hx], fun x => ?_⟩
  have h1 := norm_gradient_radial_le (d := d) (hc.differentiable one_ne_zero) h0 x
  rw [deriv_comp_rho hqd] at h1
  have h2 : ‖gradient (fun x : Point d => q (rho R δ ‖x‖)) x‖ ^ 2 ≤
      (deriv q (rho R δ ‖x‖) * tauC R δ ‖x‖) ^ 2 := by
    rw [← sq_abs (deriv q (rho R δ ‖x‖) * tauC R δ ‖x‖)]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine h2.trans ?_
  by_cases hx1 : ‖x‖ < R
  · rw [if_pos hx1, if_neg (fun h => absurd h.1 (not_le.mpr hx1)), add_zero,
      rho_eq_self hR hδ hx1.le, tauC_eq_one hδ hx1.le, mul_one]
  · rw [if_neg hx1, zero_add]
    by_cases hx2 : ‖x‖ < R + δ
    · rw [if_pos ⟨not_lt.mp hx1, hx2⟩, mul_pow]
      have h3 : deriv q (rho R δ ‖x‖) ^ 2 ≤ L ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hL _) 2
      have h4 : tauC R δ ‖x‖ ^ 2 ≤ 1 :=
        pow_le_one₀ (tauC_nonneg _ _ _) (tauC_le_one _ _ _)
      calc deriv q (rho R δ ‖x‖) ^ 2 * tauC R δ ‖x‖ ^ 2 ≤ L ^ 2 * 1 :=
            mul_le_mul h3 h4 (sq_nonneg _) (sq_nonneg _)
        _ = L ^ 2 := mul_one _
    · rw [if_neg (fun h => hx2 h.2), tauC_eq_zero hδ (not_lt.mp hx2), mul_zero]
      norm_num

end Retraction

end

section

/-! ### The target conditioned on a ball -/

section Target

/-- The standing assumptions on the parameters. -/
structure Std (ϱ χ : ℝ → ℝ) (d : ℕ) (t : ℝ) (u : Point d) : Prop where
  hd : 2 ≤ d
  hinge : HingeOK ϱ t
  hχ : IsRadialCutoff χ
  hZ : 1 ≤ capZ ϱ χ d t u
  hmap : (gamma0 d).map (lat d u) = volume.withDensity (fun s => ENNReal.ofReal (latDensity d s))
  hangZ : ∀ β : ℝ, 0 ≤ β → β ≤ 1 → angZ ϱ d t β ≤ 3.1

variable {ϱ χ : ℝ → ℝ} {d : ℕ} {t : ℝ} {u : Point d}

theorem Std.hd1 (S : Std ϱ χ d t u) : 1 ≤ d := by
  have := S.hd
  omega

theorem Aint_le (S : Std ϱ χ d t u) (r : ℝ) : Aint ϱ χ d t u r ≤ 3.1 := by
  unfold Aint
  rw [angNorm_eq_angZ S.hd S.hinge S.hmap]
  exact S.hangZ _ (bet_nonneg S.hχ r) (bet_le_one S.hχ r)

theorem capBump_bounds (S : Std ϱ χ d t u) (x : Point d) :
    0 ≤ capBump ϱ χ d t u x ∧ capBump ϱ χ d t u x ≤ 4 * t ^ 2 := by
  unfold capBump
  have h1 := S.hχ.range (‖x‖ / Real.sqrt d)
  have h2 := S.hinge.range (lat d u x)
  constructor
  · exact mul_nonneg h1.1 h2.1
  · calc χ (‖x‖ / Real.sqrt d) * hinge ϱ t (lat d u x) ≤ 1 * (4 * t ^ 2) :=
          mul_le_mul h1.2 h2.2 h2.1 zero_le_one
      _ = 4 * t ^ 2 := one_mul _

theorem BM_exp_capBump (S : Std ϱ χ d t u) : BM (fun x => Real.exp (capBump ϱ χ d t u x)) := by
  refine ⟨Real.measurable_exp.comp (measurable_capBump S.hχ S.hinge.cont), Real.exp (4 * t ^ 2),
    fun x => ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (capBump_bounds S x).2

theorem capPi_isProbabilityMeasure (S : Std ϱ χ d t u) :
    IsProbabilityMeasure (capPi ϱ χ d t u) := by
  have := gamma0_isProbabilityMeasure d
  have hZ0 : 0 < capZ ϱ χ d t u := lt_of_lt_of_le one_pos S.hZ
  have hint := (BM_exp_capBump S).integrable (gamma0 d)
  constructor
  unfold capPi
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (Filter.Eventually.of_forall fun x => by positivity),
    integral_div]
  show ENNReal.ofReal (capZ ϱ χ d t u / capZ ϱ χ d t u) = 1
  rw [div_self hZ0.ne', ENNReal.ofReal_one]

theorem integral_capPi (S : Std ϱ χ d t u) (F : Point d → ℝ) :
    ∫ x, F x ∂(capPi ϱ χ d t u) =
      (capZ ϱ χ d t u)⁻¹ * ∫ x, Real.exp (capBump ϱ χ d t u x) * F x ∂(gamma0 d) := by
  have hZ0 : 0 < capZ ϱ χ d t u := lt_of_lt_of_le one_pos S.hZ
  have hm : Measurable (fun x =>
      ENNReal.ofReal (Real.exp (capBump ϱ χ d t u x) / capZ ϱ χ d t u)) :=
    ((Real.measurable_exp.comp (measurable_capBump S.hχ S.hinge.cont)).div_const _).ennreal_ofReal
  unfold capPi
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top) F, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show (ENNReal.ofReal (Real.exp (capBump ϱ χ d t u x) / capZ ϱ χ d t u)).toReal • F x =
    (capZ ϱ χ d t u)⁻¹ * (Real.exp (capBump ϱ χ d t u x) * F x)
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ0.le), smul_eq_mul]
  field_simp

theorem integral_cond (π : Measure (Point d)) (B : Set (Point d)) (F : Point d → ℝ) :
    ∫ x, F x ∂(π[|B]) = (π.real B)⁻¹ * ∫ x in B, F x ∂π := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
  rfl

/-- On the sphere of radius `r ≥ 0` the density of the target is the angular weight. -/
theorem exp_capBump_smul (hχ : IsRadialCutoff χ) {r : ℝ} (hr : 0 ≤ r) (θ : Sph d) :
    Real.exp (capBump ϱ χ d t u (r • (θ : Point d))) = Wt ϱ χ d t u r θ := by
  show _ = Real.exp (bet χ d r * hS ϱ d t u θ)
  congr 1
  unfold capBump bet hS
  rw [norm_smul_sphere hr]
  rcases hr.eq_or_lt with h0 | h0
  · rw [← h0, zero_div, chi_eq_zero hχ (by norm_num [Set.mem_Ioo]), zero_mul, zero_mul]
  · rw [lat_smul u _ h0, lat_eq, norm_eq_of_mem_sphere θ, div_one]

theorem sphMean_bump (hχ : IsRadialCutoff χ) (F : Point d → ℝ) (R : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    sphMean (fun x => Real.exp (capBump ϱ χ d t u x) *
        (Metric.ball (0 : Point d) R).indicator F x) r =
      if r < R then Nint ϱ χ d t u F r else 0 := by
  unfold sphMean
  split_ifs with hrR
  · unfold Nint
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    have hmem : r • (θ : Point d) ∈ Metric.ball (0 : Point d) R := by
      rw [mem_ball_zero_iff, norm_smul_sphere hr]
      exact hrR
    show Real.exp (capBump ϱ χ d t u (r • (θ : Point d))) *
        (Metric.ball (0 : Point d) R).indicator F (r • (θ : Point d)) =
      F (r • (θ : Point d)) * Wt ϱ χ d t u r θ
    rw [Set.indicator_of_mem hmem, exp_capBump_smul hχ hr, mul_comm]
  · have h0 : ∀ θ : Sph d, Real.exp (capBump ϱ χ d t u (r • (θ : Point d))) *
        (Metric.ball (0 : Point d) R).indicator F (r • (θ : Point d)) = 0 := by
      intro θ
      have hmem : r • (θ : Point d) ∉ Metric.ball (0 : Point d) R := by
        rw [mem_ball_zero_iff, norm_smul_sphere hr]
        exact hrR
      rw [Set.indicator_of_notMem hmem, mul_zero]
    simp_rw [h0]
    exact integral_zero _ _

/-- The constant `c₀ = (π_u(B_R) Z_u)⁻¹`. -/
noncomputable def c0 (ϱ χ : ℝ → ℝ) (d : ℕ) (t : ℝ) (u : Point d) (R : ℝ) : ℝ :=
  ((capPi ϱ χ d t u).real (Metric.ball 0 R))⁻¹ * (capZ ϱ χ d t u)⁻¹

/-- The target conditioned on the ball of radius `R`. -/
noncomputable def muR (ϱ χ : ℝ → ℝ) (d : ℕ) (t : ℝ) (u : Point d) (R : ℝ) : Measure (Point d) :=
  (capPi ϱ χ d t u)[|Metric.ball (0 : Point d) R]

theorem c0_nonneg (S : Std ϱ χ d t u) (R : ℝ) : 0 ≤ c0 ϱ χ d t u R :=
  mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
    (inv_nonneg.mpr (le_trans zero_le_one S.hZ))

theorem muR_isProbabilityMeasure (S : Std ϱ χ d t u) {R : ℝ}
    (hB : capPi ϱ χ d t u (Metric.ball (0 : Point d) R) ≠ 0) :
    IsProbabilityMeasure (muR ϱ χ d t u R) := by
  have := capPi_isProbabilityMeasure S
  exact cond_isProbabilityMeasure hB

theorem ae_muR_lt (R : ℝ) : ∀ᵐ x ∂(muR ϱ χ d t u R), ‖x‖ < R := by
  have h := ae_cond_mem (μ := capPi ϱ χ d t u) (measurableSet_ball (x := (0 : Point d)) (ε := R))
  filter_upwards [h] with x hx
  exact mem_ball_zero_iff.mp hx

/-- Integration against the conditioned target in polar coordinates. -/
theorem integral_muR (S : Std ϱ χ d t u) (R : ℝ) {F : Point d → ℝ} (hF : BM F) :
    ∫ x, F x ∂(muR ϱ χ d t u R) =
      c0 ϱ χ d t u R *
        ∫ x, (if ‖x‖ < R then Nint ϱ χ d t u F ‖x‖ else 0) ∂(gamma0 d) := by
  have hG : BM (fun x => Real.exp (capBump ϱ χ d t u x) *
      (Metric.ball (0 : Point d) R).indicator F x) :=
    (BM_exp_capBump S).mul (hF.indicator measurableSet_ball)
  unfold muR c0
  rw [integral_cond, ← integral_indicator measurableSet_ball, integral_capPi S,
    integral_gamma0_polar S.hd1 hG, mul_assoc]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact sphMean_bump S.hχ F R (norm_nonneg x)

theorem Nint_radial (g : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Nint ϱ χ d t u (fun x => g ‖x‖) r = g r * Aint ϱ χ d t u r := by
  unfold Nint
  simp only [norm_smul_sphere hr]
  rw [integral_const_mul]
  rfl

theorem integral_muR_radial (S : Std ϱ χ d t u) (R : ℝ) {g : ℝ → ℝ} (hg : BM g) :
    ∫ x, g ‖x‖ ∂(muR ϱ χ d t u R) =
      c0 ϱ χ d t u R *
        ∫ x, (if ‖x‖ < R then g ‖x‖ * Aint ϱ χ d t u ‖x‖ else 0) ∂(gamma0 d) := by
  rw [integral_muR S R (hg.comp_measurable measurable_norm)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show (if ‖x‖ < R then Nint ϱ χ d t u (fun x => g ‖x‖) ‖x‖ else 0) =
    if ‖x‖ < R then g ‖x‖ * Aint ϱ χ d t u ‖x‖ else 0
  rw [Nint_radial g (norm_nonneg x)]

/-- The tower property: a function may be replaced by its conditional expectation on spheres. -/
theorem integral_muR_tower (S : Std ϱ χ d t u) (R : ℝ) {F : Point d → ℝ} (hF : BM F) :
    ∫ x, F x ∂(muR ϱ χ d t u R) = ∫ x, Kint ϱ χ d t u F ‖x‖ ∂(muR ϱ χ d t u R) := by
  rw [integral_muR S R hF, integral_muR_radial S R (BM_Kint S.hd1 S.hinge S.hχ hF)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show (if ‖x‖ < R then Nint ϱ χ d t u F ‖x‖ else 0) =
    if ‖x‖ < R then Kint ϱ χ d t u F ‖x‖ * Aint ϱ χ d t u ‖x‖ else 0
  rw [Kint_eq S.hinge hF.meas, div_mul_cancel₀ _ (Aint_pos S.hd1 S.hinge S.hχ _).ne']

/-- The chain rule for the entropy along the decomposition into spheres. -/
theorem Ent_muR_chain (S : Std ϱ χ d t u) {R : ℝ}
    (hB : capPi ϱ χ d t u (Metric.ball (0 : Point d) R) ≠ 0) {f : Point d → ℝ} (hfb : BM f) :
    Ent (muR ϱ χ d t u R) (fun x => f x ^ 2) =
      ∫ x, (Kint ϱ χ d t u (fun x => f x ^ 2 * Real.log (f x ^ 2)) ‖x‖ -
          Kint ϱ χ d t u (fun x => f x ^ 2) ‖x‖ *
            Real.log (Kint ϱ χ d t u (fun x => f x ^ 2) ‖x‖)) ∂(muR ϱ χ d t u R) +
        Ent (muR ϱ χ d t u R) (fun x => Kint ϱ χ d t u (fun x => f x ^ 2) ‖x‖) := by
  have := muR_isProbabilityMeasure S hB
  have hK2 : BM (fun x : Point d => Kint ϱ χ d t u (fun x => f x ^ 2) ‖x‖) :=
    (BM_Kint S.hd1 S.hinge S.hχ hfb.sq).comp_measurable measurable_norm
  have hKL : BM (fun x : Point d =>
      Kint ϱ χ d t u (fun x => f x ^ 2 * Real.log (f x ^ 2)) ‖x‖) :=
    (BM_Kint S.hd1 S.hinge S.hχ hfb.sq.mul_log).comp_measurable measurable_norm
  unfold Ent
  rw [integral_muR_tower S R hfb.sq.mul_log, integral_muR_tower S R hfb.sq,
    integral_sub (hKL.integrable _) (hK2.mul_log.integrable _)]
  ring

end Target

end

section

/-! ### The inequalities on the spheres -/

section Spheres

variable {d : ℕ}

theorem gradient_one_add_mul {f : Point d → ℝ} (hf : Differentiable ℝ f) (a ε : ℝ)
    (x : Point d) : gradient (fun y => 1 + ε * (f y - a)) x = ε • gradient f x := by
  have h1 := hasGradientAt_iff_hasFDerivAt.mp (hf x).hasGradientAt
  have h2 := ((h1.sub_const a).const_mul ε).const_add 1
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (h2.congr_fderiv ?_))
  ext v
  simp

theorem tangentGrad_one_add_mul {f : Point d → ℝ} (hf : Differentiable ℝ f) (a ε : ℝ)
    (x : Point d) : tangentGrad (fun y => 1 + ε * (f y - a)) x = ε • tangentGrad f x := by
  unfold tangentGrad
  rw [gradient_one_add_mul hf, real_inner_smul_left, smul_sub, smul_smul, mul_div_assoc]

/-- A log-Sobolev inequality on a sphere implies the Poincaré inequality with the same
constant. -/
theorem pi_of_lsi_sphere {μ : Measure (Point d)} [IsProbabilityMeasure μ] {α : ℝ}
    (hLSI : SatisfiesLSISphere μ α) {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    ∫ x, f x ^ 2 ∂μ - (∫ x, f x ∂μ) ^ 2 ≤ 1 / α * ∫ x, ‖tangentGrad f x‖ ^ 2 ∂μ := by
  have hfB : BM f := ⟨hf.continuous.measurable, C, hC⟩
  have hC0 : 0 ≤ C := (abs_nonneg (f 0)).trans (hC 0)
  have hfi := hfB.integrable μ
  have e0 := integral_sub_const_sq (μ := μ) hfB (∫ y, f y ∂μ)
  generalize ha : ∫ y, f y ∂μ = a at e0
  have hh : BM (fun x => f x - a) := hfB.sub (BM.const a)
  have hhC : ∀ x, |f x - a| ≤ 2 * C := fun x => by
    have ha_le : |a| ≤ C := by
      rw [← ha]
      have h1 : |∫ y, f y ∂μ| ≤ ∫ y, |f y| ∂μ := by
        have := norm_integral_le_integral_norm (μ := μ) f
        simpa [Real.norm_eq_abs] using this
      have h2 : ∫ y, |f y| ∂μ ≤ ∫ _, C ∂μ := integral_mono hfi.abs (integrable_const C) hC
      rw [integral_const, probReal_univ, one_smul] at h2
      exact h1.trans h2
    have h := abs_sub (f x) a
    linarith [hC x]
  have hmean : ∫ x, (f x - a) ∂μ = 0 := by
    rw [integral_sub hfi (integrable_const a), integral_const, probReal_univ, one_smul, ha,
      sub_self]
  have key := two_mul_integral_sq_le (μ := μ) hh (by linarith : (0 : ℝ) ≤ 2 * C) hhC hmean
    (A := 2 / α * ∫ x, ‖tangentGrad f x‖ ^ 2 ∂μ) (fun ε _ _ => by
      have h1 : ent μ (fun x => (1 + ε * (f x - a)) ^ 2) ≤
          2 / α * ∫ x, ‖tangentGrad (fun y => 1 + ε * (f y - a)) x‖ ^ 2 ∂μ :=
        hLSI _ (contDiff_const.add (contDiff_const.mul (hf.sub contDiff_const)))
      have e1 : ∫ x, ‖tangentGrad (fun y => 1 + ε * (f y - a)) x‖ ^ 2 ∂μ =
          ε ^ 2 * ∫ x, ‖tangentGrad f x‖ ^ 2 ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        show ‖tangentGrad (fun y => 1 + ε * (f y - a)) x‖ ^ 2 = ε ^ 2 * ‖tangentGrad f x‖ ^ 2
        rw [tangentGrad_one_add_mul (hf.differentiable (by simp)), norm_smul, mul_pow,
          Real.norm_eq_abs, sq_abs]
      rw [e1, ent_eq_Ent] at h1
      have e : 2 / α * (ε ^ 2 * ∫ x, ‖tangentGrad f x‖ ^ 2 ∂μ) =
          ε ^ 2 * (2 / α * ∫ x, ‖tangentGrad f x‖ ^ 2 ∂μ) := by ring
      rw [e] at h1
      exact h1)
  have e2 : 1 / α * ∫ x, ‖tangentGrad f x‖ ^ 2 ∂μ =
      (2 / α * ∫ x, ‖tangentGrad f x‖ ^ 2 ∂μ) / 2 := by ring
  rw [e2]
  have e3 : ∫ x, f x ^ 2 ∂μ - a ^ 2 = ∫ x, (f x - a) ^ 2 ∂μ := by
    rw [e0]
    ring
  rw [e3]
  linarith

/-- The angular log-Sobolev inequalities provided by Lemma 8.14. -/
def Ang14 (ϱ : ℝ → ℝ) (d : ℕ) (t : ℝ) (u : Point d) (c14 : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r →
    (∀ β : ℝ, 0 ≤ β → β ≤ 1 →
      SatisfiesLSISphere (scaledAngLaw ϱ d t β r u) (c14 * d / (r ^ 2 * resistance d u t))) ∧
      SatisfiesLSISphere (scaledAngLaw ϱ d t 0 r u) (c14 * d / r ^ 2)

variable {ϱ χ : ℝ → ℝ} {t : ℝ} {u : Point d}

theorem Kint_zero (S : Std ϱ χ d t u) {F : Point d → ℝ} (hF : Measurable F) :
    Kint ϱ χ d t u F 0 = F 0 := by
  have := angLaw_isProbabilityMeasure (u := u) S.hd1 S.hinge (bet_nonneg (d := d) S.hχ 0)
  rw [Kint_eq_angLaw hF]
  simp only [zero_smul]
  rw [integral_const, probReal_univ, one_smul]

theorem Kint_nonneg {F : Point d → ℝ} (hF : ∀ x, 0 ≤ F x) (r : ℝ) :
    0 ≤ Kint ϱ χ d t u F r := integral_nonneg hF

theorem sq_lt_of_mem (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    (hmem : r / Real.sqrt d ∈ Set.Ioo (1 / 2 : ℝ) (6 / 5)) : r ^ 2 < 36 / 25 * d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd'
  have h1 : r < 6 / 5 * Real.sqrt d := (div_lt_iff₀ hsd).mp hmem.2
  have h2 : r ^ 2 < (6 / 5 * Real.sqrt d) ^ 2 := pow_lt_pow_left₀ h1 hr.le two_ne_zero
  rw [mul_pow, Real.sq_sqrt hd'.le] at h2
  linarith

/-- The entropy on the sphere of radius `r < R`. -/
theorem ent_sig_le (S : Std ϱ χ d t u) {c14 : ℝ} (hc14 : 0 < c14) (h14 : Ang14 ϱ d t u c14)
    (hRt : 0 < resistance d u t) {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    Kint ϱ χ d t u (fun x => f x ^ 2 * Real.log (f x ^ 2)) r -
        Kint ϱ χ d t u (fun x => f x ^ 2) r *
          Real.log (Kint ϱ χ d t u (fun x => f x ^ 2) r) ≤
      3 / c14 * (resistance d u t + R ^ 2 / d) *
        Kint ϱ χ d t u (fun x => ‖tangentGrad f x‖ ^ 2) r := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast S.hd1
  have hT : 0 ≤ Kint ϱ χ d t u (fun x => ‖tangentGrad f x‖ ^ 2) r :=
    Kint_nonneg (fun x => sq_nonneg _) r
  have hR2 : 0 ≤ R ^ 2 / d := by positivity
  obtain ⟨hgen, hzero⟩ := h14 r hr
  by_cases hb : bet χ d r = 0
  · have key := hzero f hf
    have key' : Kint ϱ χ d t u (fun x => f x ^ 2 * Real.log (f x ^ 2)) r -
        Kint ϱ χ d t u (fun x => f x ^ 2) r *
          Real.log (Kint ϱ χ d t u (fun x => f x ^ 2) r) ≤
        2 / (c14 * d / r ^ 2) * Kint ϱ χ d t u (fun x => ‖tangentGrad f x‖ ^ 2) r := by
      unfold Kint sig
      rw [hb]
      exact key
    refine key'.trans (mul_le_mul_of_nonneg_right ?_ hT)
    have e : 2 / (c14 * d / r ^ 2) = 2 / c14 * (r ^ 2 / d) := by
      field_simp
    rw [e]
    have h1 : r ^ 2 / d ≤ R ^ 2 / d :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hr.le hrR.le 2) hd'.le
    have h2 : 2 / c14 ≤ 3 / c14 := div_le_div_of_nonneg_right (by norm_num) hc14.le
    exact mul_le_mul h2 (h1.trans (by linarith)) (by positivity) (by positivity)
  · have hmem : r / Real.sqrt d ∈ Set.Ioo (1 / 2 : ℝ) (6 / 5) := by
      by_contra hn
      exact hb (chi_eq_zero S.hχ hn)
    have hr2 := sq_lt_of_mem S.hd1 hr hmem
    have key := hgen (bet χ d r) (bet_nonneg S.hχ r) (bet_le_one S.hχ r) f hf
    have key' : Kint ϱ χ d t u (fun x => f x ^ 2 * Real.log (f x ^ 2)) r -
        Kint ϱ χ d t u (fun x => f x ^ 2) r *
          Real.log (Kint ϱ χ d t u (fun x => f x ^ 2) r) ≤
        2 / (c14 * d / (r ^ 2 * resistance d u t)) *
          Kint ϱ χ d t u (fun x => ‖tangentGrad f x‖ ^ 2) r := key
    refine key'.trans (mul_le_mul_of_nonneg_right ?_ hT)
    have e : 2 / (c14 * d / (r ^ 2 * resistance d u t)) =
        2 / c14 * (r ^ 2 / d) * resistance d u t := by
      field_simp
    rw [e]
    have h1 : r ^ 2 / d ≤ 36 / 25 := by
      rw [div_le_iff₀ hd']
      exact hr2.le
    have h3 : 2 / c14 * (r ^ 2 / d) ≤ 3 / c14 := by
      have h4 : 2 / c14 * (r ^ 2 / d) ≤ 2 / c14 * (36 / 25) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h5 : 2 / c14 * (36 / 25) ≤ 3 / c14 := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by norm_num) hc14.le
      exact h4.trans h5
    calc 2 / c14 * (r ^ 2 / d) * resistance d u t ≤ 3 / c14 * resistance d u t :=
          mul_le_mul_of_nonneg_right h3 hRt.le
      _ ≤ 3 / c14 * (resistance d u t + R ^ 2 / d) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The variance on a sphere whose radius lies in the transition region of the cutoff. -/
theorem var_sig_le (S : Std ϱ χ d t u) {c14 : ℝ} (hc14 : 0 < c14) (h14 : Ang14 ϱ d t u c14)
    (hRt : 0 < resistance d u t) {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) {r : ℝ} (hr : 0 < r)
    (hmem : r / Real.sqrt d ∈ Set.Ioo (1 / 2 : ℝ) (6 / 5)) :
    Kint ϱ χ d t u (fun x => f x ^ 2) r - Kint ϱ χ d t u f r ^ 2 ≤
      36 / 25 * (resistance d u t / c14) *
        Kint ϱ χ d t u (fun x => ‖tangentGrad f x‖ ^ 2) r := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast S.hd1
  have hT : 0 ≤ Kint ϱ χ d t u (fun x => ‖tangentGrad f x‖ ^ 2) r :=
    Kint_nonneg (fun x => sq_nonneg _) r
  have := sig_isProbabilityMeasure (u := u) S.hd1 S.hinge S.hχ r
  have hr2 := sq_lt_of_mem S.hd1 hr hmem
  have hLSI : SatisfiesLSISphere (sig ϱ χ d t u r)
      (c14 * d / (r ^ 2 * resistance d u t)) :=
    (h14 r hr).1 (bet χ d r) (bet_nonneg S.hχ r) (bet_le_one S.hχ r)
  have key := pi_of_lsi_sphere hLSI hf hC
  have key' : Kint ϱ χ d t u (fun x => f x ^ 2) r - Kint ϱ χ d t u f r ^ 2 ≤
      1 / (c14 * d / (r ^ 2 * resistance d u t)) *
        Kint ϱ χ d t u (fun x => ‖tangentGrad f x‖ ^ 2) r := key
  refine key'.trans (mul_le_mul_of_nonneg_right ?_ hT)
  have e : 1 / (c14 * d / (r ^ 2 * resistance d u t)) =
      r ^ 2 / d * (resistance d u t / c14) := by
    field_simp
  rw [e]
  have h1 : r ^ 2 / d ≤ 36 / 25 := by
    rw [div_le_iff₀ hd']
    exact hr2.le
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

end Spheres

end

section

/-! ### The log-Sobolev inequality for the radial marginal -/

section RadialLSI

variable {d : ℕ}

theorem gamma0_sphere (hd : 1 ≤ d) (R : ℝ) : gamma0 d (Metric.sphere (0 : Point d) R) = 0 := by
  have hnt : Nontrivial (Point d) := nontrivial_point hd
  have hvol : (volume : Measure (Point d)) (Metric.sphere (0 : Point d) R) = 0 :=
    Measure.addHaar_sphere volume 0 R
  unfold gamma0 gibbs
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ Metric.isClosed_sphere.measurableSet,
    setLIntegral_measure_zero _ _ hvol, mul_zero]

/-- The shell `{R ≤ ‖x‖ < R + δ}`. -/
def shell (d : ℕ) (R δ : ℝ) : Set (Point d) := {x | R ≤ ‖x‖ ∧ ‖x‖ < R + δ}

theorem measurableSet_shell (R δ : ℝ) : MeasurableSet (shell d R δ) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

theorem gamma0_shell_tendsto (hd : 1 ≤ d) (R : ℝ) :
    Filter.Tendsto (fun n : ℕ => (gamma0 d).real (shell d R (1 / ((n : ℝ) + 1))))
      Filter.atTop (𝓝 0) := by
  have := gamma0_isProbabilityMeasure d
  have hanti : Antitone (fun n : ℕ => shell d R (1 / ((n : ℝ) + 1))) := by
    intro m n hmn x hx
    refine ⟨hx.1, hx.2.trans_le ?_⟩
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hmn'
    linarith
  have hsub : (⋂ n : ℕ, shell d R (1 / ((n : ℝ) + 1))) ⊆ Metric.sphere (0 : Point d) R := by
    intro x hx
    rw [Set.mem_iInter] at hx
    rw [mem_sphere_zero_iff_norm]
    by_contra hne
    have hlt : R < ‖x‖ := lt_of_le_of_ne (hx 0).1 (Ne.symm hne)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have h2 := (hx n).2
    linarith
  have h0 : gamma0 d (⋂ n : ℕ, shell d R (1 / ((n : ℝ) + 1))) = 0 :=
    measure_mono_null hsub (gamma0_sphere hd R)
  have h1 := tendsto_measure_iInter_atTop (μ := gamma0 d)
    (s := fun n : ℕ => shell d R (1 / ((n : ℝ) + 1)))
    (fun n => (measurableSet_shell R _).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [h0] at h1
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  rw [ENNReal.toReal_zero] at h2
  exact h2

theorem BM.ite_norm_lt {F : Point d → ℝ} (hF : BM F) (R : ℝ) :
    BM (fun x => if ‖x‖ < R then F x else 0) := by
  obtain ⟨C, hC⟩ := hF.bdd
  refine ⟨Measurable.ite (measurableSet_lt measurable_norm measurable_const) hF.meas
    measurable_const, C, fun x => ?_⟩
  split_ifs
  · exact hC x
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hC x)

variable {ϱ χ : ℝ → ℝ} {t : ℝ} {u : Point d}

theorem radial_lsi_step (S : Std ϱ χ d t u) {R : ℝ} (hR : 0 < R)
    (hB : capPi ϱ χ d t u (Metric.ball (0 : Point d) R) ≠ 0) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : deriv g 0 = 0) {Cg L ε : ℝ} (hCg : ∀ r, |g r| ≤ Cg) (hL : ∀ r, |deriv g r| ≤ L)
    (hε : 0 < ε) (hlow : ∀ r, ε ≤ g r ^ 2) {δ : ℝ} (hδ : 0 < δ) :
    Ent (muR ϱ χ d t u R) (fun x => g ‖x‖ ^ 2) ≤
      62 / 15 * (∫ x, deriv g ‖x‖ ^ 2 ∂(muR ϱ χ d t u R) +
        c0 ϱ χ d t u R * L ^ 2 * (gamma0 d).real (shell d R δ)) := by
  have hμ := muR_isProbabilityMeasure S hB
  have hγ := gamma0_isProbabilityMeasure d
  have hc0 := c0_nonneg S R
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  obtain ⟨hGc, hGeq, hGgrad⟩ := radial_retract (d := d) hg hg0 hL hR hδ
  have hBMg : BM g := ⟨hg.continuous.measurable, Cg, hCg⟩
  have hGtB : BM (fun x : Point d => g (rho R δ ‖x‖)) :=
    ⟨hGc.continuous.measurable, Cg, fun x => hCg _⟩
  have hGt2 : BM (fun x : Point d => g (rho R δ ‖x‖) ^ 2) := hGtB.sq
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ∫ x : Point d, g (rho R δ ‖x‖) ^ 2 ∂(gamma0 d) := ⟨_, rfl⟩
  have hspos : 0 < s := by
    have h1 := integral_mono (μ := gamma0 d) (integrable_const ε) (hGt2.integrable _)
      (fun x => hlow _)
    rw [integral_const, probReal_univ, one_smul] at h1
    rw [hs]
    exact lt_of_lt_of_le hε h1
  have hg2 : BM (fun x : Point d => g ‖x‖ ^ 2) := hBMg.sq.comp_measurable measurable_norm
  have st1 := Ent_le_integral_Psi (μ := muR ϱ χ d t u R) hg2 (fun x => sq_nonneg _) hspos
  have hΨ : BM (fun r : ℝ => Psi s (g r ^ 2)) := hBMg.sq.comp (continuous_Psi s)
  have st2 := integral_muR_radial S R hΨ
  have hΨG : BM (fun x : Point d => Psi s (g (rho R δ ‖x‖) ^ 2)) :=
    hGt2.comp (continuous_Psi s)
  have st3 : ∫ x, (if ‖x‖ < R then Psi s (g ‖x‖ ^ 2) * Aint ϱ χ d t u ‖x‖ else 0)
        ∂(gamma0 d) ≤ ∫ x : Point d, 3.1 * Psi s (g (rho R δ ‖x‖) ^ 2) ∂(gamma0 d) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) ((hΨG.const_mul 3.1).integrable _)
      (ae_of_all _ fun x => ?_)
    · show 0 ≤ (if ‖x‖ < R then Psi s (g ‖x‖ ^ 2) * Aint ϱ χ d t u ‖x‖ else 0)
      split_ifs
      · exact mul_nonneg (Psi_nonneg hspos (sq_nonneg _)) (Aint_pos S.hd1 S.hinge S.hχ _).le
      · exact le_rfl
    · show (if ‖x‖ < R then Psi s (g ‖x‖ ^ 2) * Aint ϱ χ d t u ‖x‖ else 0) ≤
        3.1 * Psi s (g (rho R δ ‖x‖) ^ 2)
      split_ifs with hx
      · rw [hGeq x hx.le, mul_comm]
        exact mul_le_mul_of_nonneg_right (Aint_le S _) (Psi_nonneg hspos (sq_nonneg _))
      · exact mul_nonneg (by norm_num) (Psi_nonneg hspos (sq_nonneg _))
  have st4 : ∫ x : Point d, 3.1 * Psi s (g (rho R δ ‖x‖) ^ 2) ∂(gamma0 d) =
      3.1 * Ent (gamma0 d) (fun x : Point d => g (rho R δ ‖x‖) ^ 2) := by
    rw [integral_const_mul, Ent_eq_integral_Psi hGt2, hs]
  have hgradb : ∀ x : Point d, ‖gradient (fun x : Point d => g (rho R δ ‖x‖)) x‖ ≤ 2 * L := by
    intro x
    have h1 := hGgrad x
    have h2 : ‖gradient (fun x : Point d => g (rho R δ ‖x‖)) x‖ ^ 2 ≤ (2 * L) ^ 2 := by
      have h3 : (if ‖x‖ < R then deriv g ‖x‖ ^ 2 else 0) ≤ L ^ 2 := by
        split_ifs
        · rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hL _) 2
        · positivity
      have h4 : (if R ≤ ‖x‖ ∧ ‖x‖ < R + δ then L ^ 2 else 0) ≤ L ^ 2 := by
        split_ifs
        · exact le_rfl
        · positivity
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
  have st5 := gaussian_lsi hGc (fun x => hCg _) hgradb
  rw [ent_eq_Ent] at st5
  have hgr : BM (fun r : ℝ => deriv g r ^ 2) := by
    refine ⟨((hg.continuous_deriv le_rfl).pow 2).measurable, L ^ 2, fun r => ?_⟩
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hL _) 2
  have st6 : energy (gamma0 d) (fun x : Point d => g (rho R δ ‖x‖)) ≤
      ∫ x, (if ‖x‖ < R then deriv g ‖x‖ ^ 2 * Aint ϱ χ d t u ‖x‖ else 0) ∂(gamma0 d) +
        L ^ 2 * (gamma0 d).real (shell d R δ) := by
    have hU1 : BM (fun x : Point d =>
        if ‖x‖ < R then deriv g ‖x‖ ^ 2 * Aint ϱ χ d t u ‖x‖ else 0) :=
      ((hgr.comp_measurable measurable_norm).mul
        ((BM_Aint S.hd1 S.hinge S.hχ).comp_measurable measurable_norm)).ite_norm_lt R
    have hU2 : Integrable ((shell d R δ).indicator (fun _ : Point d => L ^ 2)) (gamma0 d) :=
      (integrable_const _).indicator (measurableSet_shell R δ)
    have h1 : energy (gamma0 d) (fun x : Point d => g (rho R δ ‖x‖)) ≤
        ∫ x, ((if ‖x‖ < R then deriv g ‖x‖ ^ 2 * Aint ϱ χ d t u ‖x‖ else 0) +
          (shell d R δ).indicator (fun _ : Point d => L ^ 2) x) ∂(gamma0 d) := by
      unfold energy
      refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
        ((hU1.integrable _).add hU2) (ae_of_all _ fun x => ?_)
      refine (hGgrad x).trans ?_
      have hA := one_le_Aint (u := u) S.hd1 S.hinge S.hχ ‖x‖
      refine add_le_add ?_ ?_
      · split_ifs
        · exact le_mul_of_one_le_right (sq_nonneg _) hA
        · exact le_rfl
      · by_cases hx : x ∈ shell d R δ
        · have hx' : R ≤ ‖x‖ ∧ ‖x‖ < R + δ := hx
          rw [if_pos hx', Set.indicator_of_mem hx]
        · have hx' : ¬(R ≤ ‖x‖ ∧ ‖x‖ < R + δ) := hx
          rw [if_neg hx', Set.indicator_of_notMem hx]
    rw [integral_add (hU1.integrable _) hU2,
      integral_indicator_const _ (measurableSet_shell R δ), smul_eq_mul,
      mul_comm ((gamma0 d).real (shell d R δ))] at h1
    exact h1
  have st7 := integral_muR_radial S R hgr
  calc Ent (muR ϱ χ d t u R) (fun x => g ‖x‖ ^ 2)
      ≤ ∫ x, Psi s (g ‖x‖ ^ 2) ∂(muR ϱ χ d t u R) := st1
    _ = c0 ϱ χ d t u R *
          ∫ x, (if ‖x‖ < R then Psi s (g ‖x‖ ^ 2) * Aint ϱ χ d t u ‖x‖ else 0)
            ∂(gamma0 d) := st2
    _ ≤ c0 ϱ χ d t u R *
          (3.1 * Ent (gamma0 d) (fun x : Point d => g (rho R δ ‖x‖) ^ 2)) := by
        rw [← st4]
        exact mul_le_mul_of_nonneg_left st3 hc0
    _ ≤ c0 ϱ χ d t u R * (3.1 * (4 / 3 *
          (∫ x, (if ‖x‖ < R then deriv g ‖x‖ ^ 2 * Aint ϱ χ d t u ‖x‖ else 0) ∂(gamma0 d) +
            L ^ 2 * (gamma0 d).real (shell d R δ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hc0
        have h5 := st5.trans (mul_le_mul_of_nonneg_left st6 (by norm_num))
        linarith
    _ = 62 / 15 * (∫ x, deriv g ‖x‖ ^ 2 ∂(muR ϱ χ d t u R) +
          c0 ϱ χ d t u R * L ^ 2 * (gamma0 d).real (shell d R δ)) := by
        rw [st7]
        ring

/-- The log-Sobolev inequality for radial functions under the conditioned target. -/
theorem radial_lsi (S : Std ϱ χ d t u) {R : ℝ} (hR : 0 < R)
    (hB : capPi ϱ χ d t u (Metric.ball (0 : Point d) R) ≠ 0) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : deriv g 0 = 0) {Cg L ε : ℝ} (hCg : ∀ r, |g r| ≤ Cg) (hL : ∀ r, |deriv g r| ≤ L)
    (hε : 0 < ε) (hlow : ∀ r, ε ≤ g r ^ 2) :
    Ent (muR ϱ χ d t u R) (fun x => g ‖x‖ ^ 2) ≤
      62 / 15 * ∫ x, deriv g ‖x‖ ^ 2 ∂(muR ϱ χ d t u R) := by
  have hlim := gamma0_shell_tendsto S.hd1 R
  have h1 : Filter.Tendsto (fun n : ℕ => 62 / 15 * (∫ x, deriv g ‖x‖ ^ 2 ∂(muR ϱ χ d t u R) +
      c0 ϱ χ d t u R * L ^ 2 * (gamma0 d).real (shell d R (1 / ((n : ℝ) + 1)))))
      Filter.atTop (𝓝 (62 / 15 * (∫ x, deriv g ‖x‖ ^ 2 ∂(muR ϱ χ d t u R) +
        c0 ϱ χ d t u R * L ^ 2 * 0))) :=
    ((hlim.const_mul (c0 ϱ χ d t u R * L ^ 2)).const_add _).const_mul _
  rw [mul_zero, add_zero] at h1
  exact ge_of_tendsto' h1
    (fun n => radial_lsi_step S hR hB hg hg0 hCg hL hε hlow (by positivity))

end RadialLSI

end

section

/-! ### Assembly -/

section Assembly

theorem log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
  rw [Real.log_sqrt hy.le] at h1
  linarith

/-- Removal of the regularization parameter. -/
theorem le_of_forall_shift {a b m : ℝ} (hm : 0 ≤ m)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε + ε * Real.log ((m + ε) / ε)) : a ≤ b := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 + 2 * Real.sqrt (m + 1) := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by
    have := Real.sqrt_nonneg (m + 1)
    linarith
  have hκ0 : 0 < κ := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min 1 (η / κ) := ⟨_, rfl⟩
  have he0 : 0 < e := by
    rw [he]
    exact lt_min one_pos (div_pos hη hκ0)
  have he1 : e ≤ 1 := by
    rw [he]
    exact min_le_left _ _
  have heκ : e * κ ≤ η := by
    have h1 : e ≤ η / κ := by
      rw [he]
      exact min_le_right _ _
    calc e * κ ≤ η / κ * κ := mul_le_mul_of_nonneg_right h1 hκ0.le
      _ = η := div_mul_cancel₀ _ hκ0.ne'
  have hε : 0 < e ^ 2 := by positivity
  have key := h (e ^ 2) hε
  have hsq : e ^ 2 ≤ e := by nlinarith
  have hme : 0 < m + e ^ 2 := add_pos_of_nonneg_of_pos hm hε
  have hlog : e ^ 2 * Real.log ((m + e ^ 2) / e ^ 2) ≤ 2 * e * Real.sqrt (m + 1) := by
    have hy : 0 < (m + e ^ 2) / e ^ 2 := div_pos hme hε
    have h1 := log_le_two_sqrt hy
    have h2 : Real.sqrt ((m + e ^ 2) / e ^ 2) = Real.sqrt (m + e ^ 2) / e := by
      rw [Real.sqrt_div hme.le, Real.sqrt_sq he0.le]
    have h3 : Real.sqrt (m + e ^ 2) ≤ Real.sqrt (m + 1) := Real.sqrt_le_sqrt (by nlinarith)
    rw [h2] at h1
    calc e ^ 2 * Real.log ((m + e ^ 2) / e ^ 2)
        ≤ e ^ 2 * (2 * (Real.sqrt (m + e ^ 2) / e)) := mul_le_mul_of_nonneg_left h1 hε.le
      _ = 2 * e * Real.sqrt (m + e ^ 2) := by field_simp
      _ ≤ 2 * e * Real.sqrt (m + 1) := mul_le_mul_of_nonneg_left h3 (by positivity)
  calc a ≤ b + e ^ 2 + e ^ 2 * Real.log ((m + e ^ 2) / e ^ 2) := key
    _ ≤ b + e + 2 * e * Real.sqrt (m + 1) := by linarith
    _ = b + e * κ := by
        rw [hκ]
        ring
    _ ≤ b + η := by linarith

theorem two_scale_arith {D M KR T m b Rt c14 Kχ t dd ε : ℝ} (hc14 : 0 < c14) (hRt : 0 < Rt)
    (hdd : 0 < dd) (ht4 : t ^ 4 ≤ dd) (hε : 0 < ε) (hM0 : 0 ≤ M) (hKR0 : 0 ≤ KR) (hT0 : 0 ≤ T)
    (two : D ^ 2 ≤ 4 * M * (2 * KR + 8 * t ^ 4 * b ^ 2 * (M - m ^ 2)))
    (hvar : b ≠ 0 → M - m ^ 2 ≤ 36 / 25 * (Rt / c14) * T) (hb2 : b ^ 2 ≤ Kχ ^ 2 / dd) :
    D ^ 2 / (4 * (M + ε)) ≤ 2 * KR + 12 * Kχ ^ 2 / c14 * Rt * T := by
  have hV : 8 * t ^ 4 * b ^ 2 * (M - m ^ 2) ≤ 12 * Kχ ^ 2 / c14 * Rt * T := by
    by_cases hb : b = 0
    · have e : 8 * t ^ 4 * b ^ 2 * (M - m ^ 2) = 0 := by
        rw [hb]
        ring
      rw [e]
      positivity
    · have hv := hvar hb
      have h1 : t ^ 4 * b ^ 2 ≤ Kχ ^ 2 := by
        calc t ^ 4 * b ^ 2 ≤ dd * (Kχ ^ 2 / dd) := mul_le_mul ht4 hb2 (sq_nonneg _) hdd.le
          _ = Kχ ^ 2 := by field_simp
      have h2 : 0 ≤ 36 / 25 * (Rt / c14) * T := by positivity
      have h0 : 0 ≤ Kχ ^ 2 / c14 * Rt * T := by positivity
      calc 8 * t ^ 4 * b ^ 2 * (M - m ^ 2)
          ≤ 8 * t ^ 4 * b ^ 2 * (36 / 25 * (Rt / c14) * T) :=
            mul_le_mul_of_nonneg_left hv (by positivity)
        _ = 8 * (t ^ 4 * b ^ 2) * (36 / 25 * (Rt / c14) * T) := by ring
        _ ≤ 8 * Kχ ^ 2 * (36 / 25 * (Rt / c14) * T) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
        _ = 288 / 25 * (Kχ ^ 2 / c14 * Rt * T) := by ring
        _ ≤ 12 * (Kχ ^ 2 / c14 * Rt * T) := mul_le_mul_of_nonneg_right (by norm_num) h0
        _ = 12 * Kχ ^ 2 / c14 * Rt * T := by ring
  have hU : 0 ≤ 2 * KR + 12 * Kχ ^ 2 / c14 * Rt * T := by positivity
  have hMε : 0 < 4 * (M + ε) := by linarith
  rw [div_le_iff₀ hMε]
  have h5 : D ^ 2 ≤ 4 * M * (2 * KR + 12 * Kχ ^ 2 / c14 * Rt * T) :=
    two.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  nlinarith [mul_nonneg hε.le hU]

theorem final_arith {c14 cp Kχ Rt Q T Rd : ℝ} (hc14 : 0 < c14) (hcp : 0 < cp) (hRt : 0 < Rt)
    (hcpR : 1 ≤ cp * Rt) (hQ : 0 ≤ Q) (hT : 0 ≤ T) (hRd : 0 ≤ Rd) :
    3 / c14 * (Rt + Q) * T + 62 / 15 * (2 * Rd + 12 * Kχ ^ 2 / c14 * Rt * T) ≤
      (3 / c14 + 62 / 15 * (12 * Kχ ^ 2 / c14) + 124 / 15 * cp) * (Rt + Q) * (T + Rd) := by
  have h1 : 3 / c14 * (Rt + Q) * T ≤ 3 / c14 * (Rt + Q) * (T + Rd) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hb : 0 ≤ 12 * Kχ ^ 2 / c14 := by positivity
  have h2 : 12 * Kχ ^ 2 / c14 * Rt * T ≤ 12 * Kχ ^ 2 / c14 * (Rt + Q) * (T + Rd) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hb) (by linarith) hT (by positivity)
  have h3 : Rd ≤ cp * (Rt + Q) * (T + Rd) := by
    calc Rd ≤ cp * Rt * Rd := le_mul_of_one_le_left hRd hcpR
      _ ≤ cp * (Rt + Q) * (T + Rd) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hcp.le) (by linarith) hRd
            (by positivity)
  have e : (3 / c14 + 62 / 15 * (12 * Kχ ^ 2 / c14) + 124 / 15 * cp) * (Rt + Q) * (T + Rd) =
      3 / c14 * (Rt + Q) * (T + Rd) + 62 / 15 * (12 * Kχ ^ 2 / c14 * (Rt + Q) * (T + Rd)) +
        124 / 15 * (cp * (Rt + Q) * (T + Rd)) := by ring
  rw [e]
  linarith

variable {ϱ χ : ℝ → ℝ} {d : ℕ} {t : ℝ} {u : Point d}

theorem norm_fderiv_eq_norm_gradient (f : Point d → ℝ) (x : Point d) :
    ‖fderiv ℝ f x‖ = ‖gradient f x‖ := by
  unfold gradient
  rw [LinearIsometryEquiv.norm_map]

/-- The pointwise bound for the derivative of `√(M + ε)`. -/
theorem deriv_sqrt_M_sq_le (S : Std ϱ χ d t u) {c14 Kχ : ℝ} (hc14 : 0 < c14)
    (h14 : Ang14 ϱ d t u c14) (hRt : 0 < resistance d u t) (hKχ : ∀ r, |deriv χ r| ≤ Kχ)
    (ht4 : t ^ 4 ≤ d) {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) {C G : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hG : ∀ x, ‖gradient f x‖ ≤ G) {ε : ℝ} (hε : 0 < ε) {r : ℝ}
    (hr : 0 < r) :
    deriv (Kint ϱ χ d t u (fun x => f x ^ 2)) r ^ 2 /
        (4 * (Kint ϱ χ d t u (fun x => f x ^ 2) r + ε)) ≤
      2 * Kint ϱ χ d t u (fun x => radD f x ^ 2) r +
        12 * Kχ ^ 2 / c14 * resistance d u t *
          Kint ϱ χ d t u (fun x => ‖tangentGrad f x‖ ^ 2) r := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast S.hd1
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hfb : BM f := ⟨hf.continuous.measurable, C, hC⟩
  have hG' : ∀ x, ‖fderiv ℝ f x‖ ≤ G := fun x => by
    rw [norm_fderiv_eq_norm_gradient]
    exact hG x
  exact two_scale_arith hc14 hRt hd' ht4 hε (Kint_nonneg (fun x => sq_nonneg _) r)
    (Kint_nonneg (fun x => sq_nonneg _) r) (Kint_nonneg (fun x => sq_nonneg _) r)
    (deriv_M_sq_le_pos (u := u) S.hd1 S.hinge S.hχ hf1 hfb hG' hr)
    (fun hb => var_sig_le S hc14 h14 hRt hf hC hr (bet'_ne_zero S.hχ hb))
    (bet'_sq_le (χ := χ) hKχ S.hd1 r)

/-- The entropy of the regularized radial function. -/
theorem Ent_M_eps_le (S : Std ϱ χ d t u) {c14 Kχ : ℝ} (hc14 : 0 < c14)
    (h14 : Ang14 ϱ d t u c14) (hRt : 0 < resistance d u t) (hKχ : ∀ r, |deriv χ r| ≤ Kχ)
    (ht4 : t ^ 4 ≤ d) {R : ℝ} (hR : 0 < R)
    (hB : capPi ϱ χ d t u (Metric.ball (0 : Point d) R) ≠ 0) {f : Point d → ℝ}
    (hf : ContDiff ℝ ∞ f) {C G : ℝ} (hC : ∀ x, |f x| ≤ C) (hG : ∀ x, ‖gradient f x‖ ≤ G)
    {ε : ℝ} (hε : 0 < ε) :
    Ent (muR ϱ χ d t u R) (fun x => Kint ϱ χ d t u (fun x => f x ^ 2) ‖x‖ + ε) ≤
      62 / 15 * (2 * ∫ x, radD f x ^ 2 ∂(muR ϱ χ d t u R) +
        12 * Kχ ^ 2 / c14 * resistance d u t *
          ∫ x, ‖tangentGrad f x‖ ^ 2 ∂(muR ϱ χ d t u R)) := by
  have hμ := muR_isProbabilityMeasure S hB
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hfb : BM f := ⟨hf.continuous.measurable, C, hC⟩
  have hG' : ∀ x, ‖fderiv ℝ f x‖ ≤ G := fun x => by
    rw [norm_fderiv_eq_norm_gradient]
    exact hG x
  have hM0 : ∀ r, 0 ≤ Kint ϱ χ d t u (fun x => f x ^ 2) r := fun r =>
    Kint_nonneg (fun x => sq_nonneg _) r
  have hMc := contDiff_M (u := u) S.hd1 S.hinge S.hχ hf1 hfb hG'
  have hpos : ∀ r, 0 < Kint ϱ χ d t u (fun x => f x ^ 2) r + ε := fun r =>
    add_pos_of_nonneg_of_pos (hM0 r) hε
  have hgc : ContDiff ℝ 1 (fun r => Real.sqrt (Kint ϱ χ d t u (fun x => f x ^ 2) r + ε)) :=
    (hMc.add contDiff_const).sqrt (fun r => (hpos r).ne')
  have hgd : ∀ r, deriv (fun r => Real.sqrt (Kint ϱ χ d t u (fun x => f x ^ 2) r + ε)) r =
      deriv (Kint ϱ χ d t u (fun x => f x ^ 2)) r /
        (2 * Real.sqrt (Kint ϱ χ d t u (fun x => f x ^ 2) r + ε)) := fun r =>
    ((((hMc.differentiable one_ne_zero) r).hasDerivAt.add_const ε).sqrt (hpos r).ne').deriv
  have hg0 : deriv (fun r => Real.sqrt (Kint ϱ χ d t u (fun x => f x ^ 2) r + ε)) 0 = 0 := by
    rw [hgd, deriv_M_zero S.hd1 S.hinge S.hχ hf1 hfb hG', zero_div]
  have hgsq : ∀ r, Real.sqrt (Kint ϱ χ d t u (fun x => f x ^ 2) r + ε) ^ 2 =
      Kint ϱ χ d t u (fun x => f x ^ 2) r + ε := fun r => Real.sq_sqrt (hpos r).le
  obtain ⟨CM, hCM⟩ := (BM_Kint (u := u) S.hd1 S.hinge S.hχ hfb.sq).bdd
  obtain ⟨K, hK⟩ := exists_deriv_M_bound (u := u) S.hd1 S.hinge S.hχ hf1 hfb hG'
  have hCg : ∀ r, |Real.sqrt (Kint ϱ χ d t u (fun x => f x ^ 2) r + ε)| ≤
      Real.sqrt (CM + ε) := fun r => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := le_abs_self (Kint ϱ χ d t u (fun x => f x ^ 2) r)
    have h2 := hCM r
    exact Real.sqrt_le_sqrt (by linarith)
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hL : ∀ r, |deriv (fun r => Real.sqrt (Kint ϱ χ d t u (fun x => f x ^ 2) r + ε)) r| ≤
      K / (2 * Real.sqrt ε) := fun r => by
    have hs1 : 0 < Real.sqrt (Kint ϱ χ d t u (fun x => f x ^ 2) r + ε) :=
      Real.sqrt_pos.mpr (hpos r)
    have hs2 : Real.sqrt ε ≤ Real.sqrt (Kint ϱ χ d t u (fun x => f x ^ 2) r + ε) :=
      Real.sqrt_le_sqrt (by linarith [hM0 r])
    rw [hgd, abs_div, abs_of_pos (by linarith : 0 <
      2 * Real.sqrt (Kint ϱ χ d t u (fun x => f x ^ 2) r + ε))]
    exact div_le_div₀ ((abs_nonneg _).trans (hK r)) (hK r) (by linarith) (by linarith)
  have key := radial_lsi S hR hB hgc hg0 hCg hL hε (fun r => by
    rw [hgsq]
    linarith [hM0 r])
  have e1 : (fun x : Point d => Real.sqrt (Kint ϱ χ d t u (fun x => f x ^ 2) ‖x‖ + ε) ^ 2) =
      fun x => Kint ϱ χ d t u (fun x => f x ^ 2) ‖x‖ + ε := funext fun x => hgsq _
  rw [e1] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hRB : BM (fun x => radD f x ^ 2) := BM_radD_sq hf1 hG
  have hTB : BM (fun x => ‖tangentGrad f x‖ ^ 2) := BM_tangentGrad_sq hf1 hG
  have hKR : BM (fun x : Point d => Kint ϱ χ d t u (fun x => radD f x ^ 2) ‖x‖) :=
    (BM_Kint S.hd1 S.hinge S.hχ hRB).comp_measurable measurable_norm
  have hKT : BM (fun x : Point d => Kint ϱ χ d t u (fun x => ‖tangentGrad f x‖ ^ 2) ‖x‖) :=
    (BM_Kint S.hd1 S.hinge S.hχ hTB).comp_measurable measurable_norm
  rw [integral_muR_tower S R hRB, integral_muR_tower S R hTB, ← integral_const_mul,
    ← integral_const_mul, ← integral_add ((hKR.const_mul 2).integrable _)
      ((hKT.const_mul _).integrable _)]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
    (((hKR.const_mul 2).integrable _).add ((hKT.const_mul _).integrable _))
    (ae_of_all _ fun x => ?_)
  show deriv (fun r => Real.sqrt (Kint ϱ χ d t u (fun x => f x ^ 2) r + ε)) ‖x‖ ^ 2 ≤
    2 * Kint ϱ χ d t u (fun x => radD f x ^ 2) ‖x‖ +
      12 * Kχ ^ 2 / c14 * resistance d u t *
        Kint ϱ χ d t u (fun x => ‖tangentGrad f x‖ ^ 2) ‖x‖
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0, hg0]
    have h1 := Kint_nonneg (ϱ := ϱ) (χ := χ) (t := t) (u := u) (F := fun x => radD f x ^ 2)
      (fun x => sq_nonneg _) 0
    have h2 := Kint_nonneg (ϱ := ϱ) (χ := χ) (t := t) (u := u)
      (F := fun x => ‖tangentGrad f x‖ ^ 2) (fun x => sq_nonneg _) 0
    have e0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [e0]
    positivity
  · rw [hgd, div_pow, mul_pow, hgsq]
    have h3 := deriv_sqrt_M_sq_le S hc14 h14 hRt hKχ ht4 hf hC hG hε h0
    have e : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [e]
    exact h3

/-- The entropies on the spheres, integrated over the radius. -/
theorem int_ent_sig_le (S : Std ϱ χ d t u) {c14 : ℝ} (hc14 : 0 < c14)
    (h14 : Ang14 ϱ d t u c14) (hRt : 0 < resistance d u t) {R : ℝ}
    (hB : capPi ϱ χ d t u (Metric.ball (0 : Point d) R) ≠ 0) {f : Point d → ℝ}
    (hf : ContDiff ℝ ∞ f) {C G : ℝ} (hC : ∀ x, |f x| ≤ C) (hG : ∀ x, ‖gradient f x‖ ≤ G) :
    ∫ x, (Kint ϱ χ d t u (fun x => f x ^ 2 * Real.log (f x ^ 2)) ‖x‖ -
        Kint ϱ χ d t u (fun x => f x ^ 2) ‖x‖ *
          Real.log (Kint ϱ χ d t u (fun x => f x ^ 2) ‖x‖)) ∂(muR ϱ χ d t u R) ≤
      3 / c14 * (resistance d u t + R ^ 2 / d) *
        ∫ x, ‖tangentGrad f x‖ ^ 2 ∂(muR ϱ χ d t u R) := by
  have hμ := muR_isProbabilityMeasure S hB
  have hd' : (0 : ℝ) < d := by exact_mod_cast S.hd1
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hfb : BM f := ⟨hf.continuous.measurable, C, hC⟩
  have hTB : BM (fun x => ‖tangentGrad f x‖ ^ 2) := BM_tangentGrad_sq hf1 hG
  have hK2 : BM (fun x : Point d => Kint ϱ χ d t u (fun x => f x ^ 2) ‖x‖) :=
    (BM_Kint S.hd1 S.hinge S.hχ hfb.sq).comp_measurable measurable_norm
  have hKL : BM (fun x : Point d =>
      Kint ϱ χ d t u (fun x => f x ^ 2 * Real.log (f x ^ 2)) ‖x‖) :=
    (BM_Kint S.hd1 S.hinge S.hχ hfb.sq.mul_log).comp_measurable measurable_norm
  have hKT : BM (fun x : Point d => Kint ϱ χ d t u (fun x => ‖tangentGrad f x‖ ^ 2) ‖x‖) :=
    (BM_Kint S.hd1 S.hinge S.hχ hTB).comp_measurable measurable_norm
  rw [integral_muR_tower S R hTB, ← integral_const_mul]
  refine integral_mono_ae ((hKL.sub hK2.mul_log).integrable _) ((hKT.const_mul _).integrable _) ?_
  filter_upwards [ae_muR_lt (ϱ := ϱ) (χ := χ) (t := t) (u := u) R] with x hx
  show Kint ϱ χ d t u (fun x => f x ^ 2 * Real.log (f x ^ 2)) ‖x‖ -
      Kint ϱ χ d t u (fun x => f x ^ 2) ‖x‖ *
        Real.log (Kint ϱ χ d t u (fun x => f x ^ 2) ‖x‖) ≤
    3 / c14 * (resistance d u t + R ^ 2 / d) *
      Kint ϱ χ d t u (fun x => ‖tangentGrad f x‖ ^ 2) ‖x‖
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0, Kint_zero S hfb.sq.mul_log.meas, Kint_zero S hfb.sq.meas, sub_self]
    have h2 := Kint_nonneg (ϱ := ϱ) (χ := χ) (t := t) (u := u)
      (F := fun x => ‖tangentGrad f x‖ ^ 2) (fun x => sq_nonneg _) 0
    positivity
  · exact ent_sig_le S hc14 h14 hRt hf h0 hx

/-- The local inequality for bounded smooth functions with bounded gradient. -/
theorem ent_le_of_bounded (S : Std ϱ χ d t u) {c14 cp Kχ : ℝ} (hc14 : 0 < c14)
    (h14 : Ang14 ϱ d t u c14) (hRt : 0 < resistance d u t) (hcp : 0 < cp)
    (hcpR : 1 ≤ cp * resistance d u t) (hKχ : ∀ r, |deriv χ r| ≤ Kχ) (ht4 : t ^ 4 ≤ d)
    {R : ℝ} (hR : 0 < R) (hB : capPi ϱ χ d t u (Metric.ball (0 : Point d) R) ≠ 0)
    {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) {C G : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hG : ∀ x, ‖gradient f x‖ ≤ G) :
    Ent (muR ϱ χ d t u R) (fun x => f x ^ 2) ≤
      (3 / c14 + 62 / 15 * (12 * Kχ ^ 2 / c14) + 124 / 15 * cp) *
        (resistance d u t + R ^ 2 / d) * energy (muR ϱ χ d t u R) f := by
  have hμ := muR_isProbabilityMeasure S hB
  have hd' : (0 : ℝ) < d := by exact_mod_cast S.hd1
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hfb : BM f := ⟨hf.continuous.measurable, C, hC⟩
  have hRB : BM (fun x => radD f x ^ 2) := BM_radD_sq hf1 hG
  have hTB : BM (fun x => ‖tangentGrad f x‖ ^ 2) := BM_tangentGrad_sq hf1 hG
  have hK2 : BM (fun x : Point d => Kint ϱ χ d t u (fun x => f x ^ 2) ‖x‖) :=
    (BM_Kint S.hd1 S.hinge S.hχ hfb.sq).comp_measurable measurable_norm
  have hK2nn : ∀ x : Point d, 0 ≤ Kint ϱ χ d t u (fun x => f x ^ 2) ‖x‖ := fun x =>
    Kint_nonneg (fun y => sq_nonneg _) _
  have hen : energy (muR ϱ χ d t u R) f =
      ∫ x, ‖tangentGrad f x‖ ^ 2 ∂(muR ϱ χ d t u R) +
        ∫ x, radD f x ^ 2 ∂(muR ϱ χ d t u R) := by
    unfold energy
    rw [← integral_add (hTB.integrable _) (hRB.integrable _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show ‖gradient f x‖ ^ 2 = ‖tangentGrad f x‖ ^ 2 + radD f x ^ 2
    rw [norm_tangentGrad_sq]
    ring
  have hT0 : 0 ≤ ∫ x, ‖tangentGrad f x‖ ^ 2 ∂(muR ϱ χ d t u R) :=
    integral_nonneg fun x => sq_nonneg _
  have hR0 : 0 ≤ ∫ x, radD f x ^ 2 ∂(muR ϱ χ d t u R) := integral_nonneg fun x => sq_nonneg _
  have hm0 : 0 ≤ ∫ x, Kint ϱ χ d t u (fun x => f x ^ 2) ‖x‖ ∂(muR ϱ χ d t u R) :=
    integral_nonneg hK2nn
  have chain := Ent_muR_chain S hB hfb
  have ang := int_ent_sig_le S hc14 h14 hRt hB hf hC hG
  have key : Ent (muR ϱ χ d t u R) (fun x => f x ^ 2) ≤
      3 / c14 * (resistance d u t + R ^ 2 / d) *
          ∫ x, ‖tangentGrad f x‖ ^ 2 ∂(muR ϱ χ d t u R) +
        62 / 15 * (2 * ∫ x, radD f x ^ 2 ∂(muR ϱ χ d t u R) +
          12 * Kχ ^ 2 / c14 * resistance d u t *
            ∫ x, ‖tangentGrad f x‖ ^ 2 ∂(muR ϱ χ d t u R)) := by
    refine le_of_forall_shift hm0 fun ε hε => ?_
    have rad := Ent_M_eps_le S hc14 h14 hRt hKχ ht4 hR hB hf hC hG hε
    have shift := Ent_le_Ent_add (μ := muR ϱ χ d t u R) hK2 hK2nn hε
    rw [chain]
    linarith
  rw [hen]
  exact key.trans (final_arith hc14 hcp hRt hcpR (by positivity) hT0 hR0)

/-- The local log-Sobolev inequality, given the angular inequalities of Lemma 8.14. -/
theorem main_step (S : Std ϱ χ d t u) {c14 cp Kχ : ℝ} (hc14 : 0 < c14)
    (h14 : Ang14 ϱ d t u c14) (hRt : 0 < resistance d u t) (hcp : 0 < cp)
    (hcpR : 1 ≤ cp * resistance d u t) (hKχ : ∀ r, |deriv χ r| ≤ Kχ) (ht4 : t ^ 4 ≤ d)
    {R : ℝ} (hR : 0 < R) :
    SatisfiesLSISmooth ((capPi ϱ χ d t u)[|Metric.ball (0 : Point d) R])
      (2 / (3 / c14 + 62 / 15 * (12 * Kχ ^ 2 / c14) + 124 / 15 * cp) /
        (resistance d u t + R ^ 2 / d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast S.hd1
  intro f hf
  by_cases hB : capPi ϱ χ d t u (Metric.ball (0 : Point d) R) = 0
  · have h0 : (capPi ϱ χ d t u)[|Metric.ball (0 : Point d) R] = 0 := by
      rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hB, smul_zero]
    rw [h0]
    simp [ent, energy]
  · let φ : ContDiffBump (0 : Point d) := ⟨R, R + 1, hR, by linarith⟩
    have hft : ContDiff ℝ ∞ (fun x => φ x * f x) := φ.contDiff.mul hf
    have hcs : HasCompactSupport (fun x => φ x * f x) := φ.hasCompactSupport.mul_right
    obtain ⟨⟨C, hC⟩, ⟨G, hG⟩⟩ := exists_bound_of_compactSupport hft hcs
    have key := ent_le_of_bounded S hc14 h14 hRt hcp hcpR hKχ ht4 hR hB hft hC hG
    have hae : ∀ᵐ x ∂(muR ϱ χ d t u R), ‖x‖ < R := ae_muR_lt R
    have heq : ∀ x : Point d, ‖x‖ < R → φ x * f x = f x := fun x hx => by
      rw [φ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx.le), one_mul]
    have hgrad : ∀ x : Point d, ‖x‖ < R →
        gradient (fun x => φ x * f x) x = gradient f x := fun x hx => by
      have hev : (fun x => φ x * f x) =ᶠ[𝓝 x] f :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx))
          (fun y hy => heq y (mem_ball_zero_iff.mp hy))
      unfold gradient
      rw [hev.fderiv_eq]
    have e1 : Ent (muR ϱ χ d t u R) (fun x => (φ x * f x) ^ 2) =
        Ent (muR ϱ χ d t u R) (fun x => f x ^ 2) := by
      unfold Ent
      have i1 : ∫ x, (φ x * f x) ^ 2 * Real.log ((φ x * f x) ^ 2) ∂(muR ϱ χ d t u R) =
          ∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂(muR ϱ χ d t u R) := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with x hx
        rw [heq x hx]
      have i2 : ∫ x, (φ x * f x) ^ 2 ∂(muR ϱ χ d t u R) =
          ∫ x, f x ^ 2 ∂(muR ϱ χ d t u R) := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with x hx
        rw [heq x hx]
      rw [i1, i2]
    have e2 : energy (muR ϱ χ d t u R) (fun x => φ x * f x) = energy (muR ϱ χ d t u R) f := by
      unfold energy
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hgrad x hx]
    rw [e1, e2] at key
    have hC1 : 0 < 3 / c14 + 62 / 15 * (12 * Kχ ^ 2 / c14) + 124 / 15 * cp := by positivity
    have hQ : 0 < resistance d u t + R ^ 2 / d := by positivity
    have e3 : 2 / (2 / (3 / c14 + 62 / 15 * (12 * Kχ ^ 2 / c14) + 124 / 15 * cp) /
        (resistance d u t + R ^ 2 / d)) =
        (3 / c14 + 62 / 15 * (12 * Kχ ^ 2 / c14) + 124 / 15 * cp) *
          (resistance d u t + R ^ 2 / d) := by
      field_simp
    rw [e3]
    exact key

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

end Assembly

end

end SampQueryLB.LSISampling.LocalLSI

open SampQueryLB.LSISampling SampQueryLB.LSISampling.LocalLSI

theorem solution (ϱ χ : ℝ → ℝ) (hϱ : IsMollifier ϱ) (hχ : IsRadialCutoff χ) :
    ∃ D : ℝ, 0 < D ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ u : Point d, ‖u‖ = 1 → ∀ R : ℝ, 0 < R →
        SatisfiesLSISmooth ((capPi ϱ χ d t u)[|Metric.ball (0 : Point d) R])
          (c / (resistance d u t + R ^ 2 / d)) := by
  obtain ⟨D5, hD5, cm, hcm, cp, hcp, h5⟩ := lemma_8_5
  obtain ⟨D6, hD6, h6⟩ := lemma_8_6 ϱ χ hϱ hχ
  obtain ⟨D14, hD14, c14, hc14, h14⟩ := lemma_8_14 ϱ hϱ
  obtain ⟨C2, -, h2⟩ := lemma_8_2 ϱ hϱ
  obtain ⟨Kχ, -, hKχ⟩ := exists_deriv_chi_bound hχ
  refine ⟨max (max D5 D6) (max D14 1), by positivity,
    2 / (3 / c14 + 62 / 15 * (12 * Kχ ^ 2 / c14) + 124 / 15 * cp), by positivity, ?_⟩
  intro t ht d hd u hu R hR
  have ht4 : (0 : ℝ) < t ^ 4 := by positivity
  have hD : ∀ D' : ℝ, D' ≤ max (max D5 D6) (max D14 1) → D' * t ^ 4 ≤ d := fun D' hD' =>
    (mul_le_mul_of_nonneg_right hD' ht4.le).trans hd
  have hd5 := hD D5 ((le_max_left _ _).trans (le_max_left _ _))
  have hd6 := hD D6 ((le_max_right _ _).trans (le_max_left _ _))
  have hd14 := hD D14 ((le_max_left _ _).trans (le_max_right _ _))
  have hd1 := hD 1 ((le_max_right _ _).trans (le_max_right _ _))
  rw [one_mul] at hd1
  have hd2 : 2 ≤ d := by
    have h256 : (256 : ℝ) ≤ t ^ 4 := by
      have : (4 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht 4
      norm_num at this
      exact this
    have : (2 : ℝ) ≤ d := by linarith
    exact_mod_cast this
  obtain ⟨hmap, -, -, htail, -⟩ := h5 t ht d hd5 u hu
  obtain ⟨hang, hrest⟩ := h6 t ht d hd6
  obtain ⟨hZ, -, -, -⟩ := hrest u hu
  obtain ⟨hsm, -, hh, -⟩ := h2 t ht
  obtain ⟨hRt, hcpR⟩ := resistance_facts ht hcm hcp htail
  have S : Std ϱ χ d t u :=
    ⟨hd2, ⟨hsm.continuous, hh⟩, hχ, hZ.1, hmap, fun β h0 h1 => (hang β h0 h1).2⟩
  exact main_step S hc14 (h14 t ht d hd14 u hu) hRt hcp hcpR hKχ hd1 hR
