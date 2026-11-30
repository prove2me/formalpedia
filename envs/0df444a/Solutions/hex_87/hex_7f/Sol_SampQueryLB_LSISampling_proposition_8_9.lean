-- Prove2me | solution 1 for SampQueryLB.LSISampling.proposition_8_9
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-11-30T11:33:21.593568+00:00
-- url     : https://prove2.me/submissions/60c69da9-d7b0-4ac4-9874-84d5fc019fce

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap
import Theorems.hex_09.hex_3c.Thm_SampQueryLB_LSISampling_lemma_8_2
import Theorems.hex_d9.hex_2a.Thm_SampQueryLB_LSISampling_lemma_8_5
import Theorems.hex_01.hex_e2.Thm_SampQueryLB_LSISampling_lemma_8_6

/-!
# Proposition 8.9 — the target passes the cap test

`π_u(T_u) > 0.55` for `t ≥ 4`, `d ≥ D t⁴` and every unit vector `u`, where
`T_u = {x : |s_u(x)| ≥ t}`.

The proof is a reduction to Lemma 8.2 (the capped hinge), Lemma 8.5 (the law of the latitude under
`γ_0` and the lower bound `q_d ≥ 0.99 φ` on `|s| ≤ 3t`) and Lemma 8.6 (`Z_u ≤ 3.1`).

* On the radial window `W = {7/10 ≤ ‖x‖/√d ≤ 19/20}` the cutoff equals one, so the density of
  `Z_u π_u` with respect to `γ_0` is `e^{h_t(s_u)}` there; off the window `e^{h_t(s_u)} ≤ e^{4t²}`.
  Hence `Z_u π_u(T_u) ≥ ∫ 1_{|s_u| ≥ t} e^{h_t(s_u)} dγ_0 - e^{4t²} γ_0(Wᶜ)`.
* `γ_0(Wᶜ) ≤ 2 e^{-d/110}` by Chernoff's bound for `‖x‖²`, whose moment generating function under
  `γ_0 = N(0, (2/3) I_d)` is `((3/4)/(3/4 - c))^{d/2}`.
* The first integral equals `∫_{|s| ≥ t} e^{h_t} q_d`, and on `t ≤ |s| ≤ 3t` completing the square
  gives `e^{h_t(s)} q_d(s) ≥ 0.99 e^{-2η} φ(|s| - 2t)`; Chernoff's bound for the standard Gaussian
  gives `∫_{-t}^{t} φ ≥ 1 - 2 e^{-t²/2}`.
-/

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace SampQueryLB.LSISampling.TargetTest

open SampQueryLB.LSISampling

/-! ## The standard Gaussian density -/

theorem phi_nonneg (s : ℝ) : 0 ≤ phi s :=
  div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

theorem phi_eq : phi = fun s : ℝ => Real.exp (-(1 / 2) * s ^ 2) / Real.sqrt (2 * Real.pi) := by
  funext s
  unfold phi
  congr 2
  ring

theorem integrable_phi : Integrable phi := by
  rw [phi_eq]
  exact (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).div_const _

theorem integral_phi : ∫ s, phi s = 1 := by
  have h2 : (0 : ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [phi_eq, integral_div, integral_gaussian, show Real.pi / (1 / 2) = 2 * Real.pi by ring]
  exact div_self h2.ne'

/-- Completing the square: an exponential tilt of the Gaussian density is a translate of it. -/
theorem tilt_phi (a s : ℝ) : Real.exp (a * s - a ^ 2 / 2) * phi s = phi (s - a) := by
  unfold phi
  rw [← mul_div_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The Gaussian density minus its two translates by `±t`, weighted by `e^{-t²/2}`. -/
noncomputable def psi (t v : ℝ) : ℝ :=
  phi v - Real.exp (-t ^ 2 / 2) * phi (v - t) - Real.exp (-t ^ 2 / 2) * phi (v + t)

/-- Chernoff's bound in pointwise form: `psi t` lies below the density cut off at `[-t, t]`. -/
theorem psi_le {t : ℝ} (ht : 0 ≤ t) (v : ℝ) : psi t v ≤ if |v| ≤ t then phi v else 0 := by
  have e1 : Real.exp (-t ^ 2 / 2) * phi (v - t) = Real.exp (t * (v - t)) * phi v := by
    rw [← tilt_phi t v, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : Real.exp (-t ^ 2 / 2) * phi (v + t) = Real.exp (t * (-v - t)) * phi v := by
    have h := tilt_phi (-t) v
    rw [sub_neg_eq_add] at h
    rw [← h, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hp := phi_nonneg v
  unfold psi
  split_ifs with h
  · have h1 := mul_nonneg (Real.exp_pos (-t ^ 2 / 2)).le (phi_nonneg (v - t))
    have h2 := mul_nonneg (Real.exp_pos (-t ^ 2 / 2)).le (phi_nonneg (v + t))
    linarith
  · rw [e1, e2]
    rw [not_le] at h
    have h3 := mul_nonneg (Real.exp_pos (t * (v - t))).le hp
    have h4 := mul_nonneg (Real.exp_pos (t * (-v - t))).le hp
    rcases lt_abs.mp h with h | h
    · have h5 : 1 ≤ Real.exp (t * (v - t)) := Real.one_le_exp (mul_nonneg ht (by linarith))
      nlinarith
    · have h5 : 1 ≤ Real.exp (t * (-v - t)) := Real.one_le_exp (mul_nonneg ht (by linarith))
      nlinarith

theorem integrable_psi (t : ℝ) : Integrable (psi t) := by
  have h1 : Integrable (fun v => Real.exp (-t ^ 2 / 2) * phi (v - t)) :=
    (integrable_phi.comp_sub_right t).const_mul _
  have h2 : Integrable (fun v => Real.exp (-t ^ 2 / 2) * phi (v + t)) :=
    (integrable_phi.comp_add_right t).const_mul _
  exact (integrable_phi.sub h1).sub h2

theorem integral_psi (t : ℝ) : ∫ v, psi t v = 1 - 2 * Real.exp (-t ^ 2 / 2) := by
  have h1 : Integrable (fun v => Real.exp (-t ^ 2 / 2) * phi (v - t)) :=
    (integrable_phi.comp_sub_right t).const_mul _
  have h2 : Integrable (fun v => Real.exp (-t ^ 2 / 2) * phi (v + t)) :=
    (integrable_phi.comp_add_right t).const_mul _
  have h0 : Integrable (fun v => phi v - Real.exp (-t ^ 2 / 2) * phi (v - t)) :=
    integrable_phi.sub h1
  unfold psi
  rw [integral_sub h0 h2, integral_sub integrable_phi h1,
    integral_const_mul, integral_const_mul, integral_sub_right_eq_self phi t,
    integral_add_right_eq_self phi t, integral_phi]
  ring

/-! ## The base measure `γ_0` and the concentration of the radius -/

theorem integral_exp_neg_sq (d : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ x : Point d, Real.exp (-b * ‖x‖ ^ 2) = (Real.pi / b) ^ ((d : ℝ) / 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin]

theorem integrable_exp_neg_sq (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Point d => Real.exp (-b * ‖x‖ ^ 2)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_neg_sq d hb]
  positivity

theorem exp_neg_baseB (d : ℕ) :
    (fun x : Point d => Real.exp (-baseB d x)) = fun x => Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) := by
  funext x
  unfold baseB
  rw [neg_mul]

theorem partition_baseB (d : ℕ) :
    partition (baseB d) = ENNReal.ofReal ((Real.pi / (3 / 4)) ^ ((d : ℝ) / 2)) := by
  have hI : Integrable (fun x : Point d => Real.exp (-baseB d x)) := by
    rw [exp_neg_baseB]
    exact integrable_exp_neg_sq d (by norm_num)
  have h : ENNReal.ofReal (∫ x : Point d, Real.exp (-baseB d x)) = partition (baseB d) := by
    rw [ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    rfl
  rw [← h, exp_neg_baseB, integral_exp_neg_sq d (by norm_num)]

theorem gamma0_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (gamma0 d) := by
  have hpos : (0 : ℝ) < (Real.pi / (3 / 4)) ^ ((d : ℝ) / 2) := by positivity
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

theorem measurable_gibbsDensity_baseB (d : ℕ) : Measurable (gibbsDensity (baseB d)) := by
  unfold gibbsDensity baseB
  exact (Real.measurable_exp.comp ((measurable_norm.pow_const 2).const_mul _).neg).ennreal_ofReal

/-- Integration against `γ_0` in terms of Lebesgue measure. -/
theorem lintegral_gamma0 {d : ℕ} {f : Point d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂gamma0 d =
      (partition (baseB d))⁻¹ * ∫⁻ x, gibbsDensity (baseB d) x * f x := by
  unfold gamma0 gibbs
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gibbsDensity_baseB d) hf]
  rfl

/-- The moment generating function of `‖x‖²` under `γ_0 = N(0, (2/3) I_d)`. -/
theorem lintegral_exp_sq_gamma0 (d : ℕ) {c : ℝ} (hc : c < 3 / 4) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (c * ‖x‖ ^ 2)) ∂gamma0 d =
      ENNReal.ofReal (((3 / 4) / (3 / 4 - c)) ^ ((d : ℝ) / 2)) := by
  have hb : 0 < 3 / 4 - c := by linarith
  have hm : Measurable (fun x : Point d => ENNReal.ofReal (Real.exp (c * ‖x‖ ^ 2))) :=
    (Real.measurable_exp.comp ((measurable_norm.pow_const 2).const_mul _)).ennreal_ofReal
  have h1 : ∀ x : Point d,
      gibbsDensity (baseB d) x * ENNReal.ofReal (Real.exp (c * ‖x‖ ^ 2)) =
        ENNReal.ofReal (Real.exp (-(3 / 4 - c) * ‖x‖ ^ 2)) := by
    intro x
    unfold gibbsDensity baseB
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have hp1 : (0 : ℝ) < (Real.pi / (3 / 4)) ^ ((d : ℝ) / 2) := by positivity
  rw [lintegral_gamma0 hm, partition_baseB]
  simp_rw [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_sq d hb)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le), integral_exp_neg_sq d hb,
    ← ENNReal.ofReal_inv_of_pos hp1, ← ENNReal.ofReal_mul (inv_pos.mpr hp1).le]
  congr 1
  rw [← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

/-- Chernoff's bound for `‖x‖²` under `γ_0`. -/
theorem gamma0_chernoff (d : ℕ) {c : ℝ} (hc : c < 3 / 4) (e : ℝ) :
    gamma0 d {x | 0 ≤ c * ‖x‖ ^ 2 + e} ≤
      ENNReal.ofReal (Real.exp e * ((3 / 4) / (3 / 4 - c)) ^ ((d : ℝ) / 2)) := by
  have hS : MeasurableSet {x : Point d | 0 ≤ c * ‖x‖ ^ 2 + e} :=
    measurableSet_le measurable_const (((measurable_norm.pow_const 2).const_mul c).add_const e)
  calc gamma0 d {x | 0 ≤ c * ‖x‖ ^ 2 + e}
      = ∫⁻ x, ({x : Point d | 0 ≤ c * ‖x‖ ^ 2 + e}).indicator 1 x ∂gamma0 d :=
        (lintegral_indicator_one hS).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp e) * ENNReal.ofReal (Real.exp (c * ‖x‖ ^ 2))
          ∂gamma0 d := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ {x : Point d | 0 ≤ c * ‖x‖ ^ 2 + e}
        · have hx' : 0 ≤ c * ‖x‖ ^ 2 + e := hx
          rw [Set.indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_add, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
        · rw [Set.indicator_of_notMem hx]
          exact zero_le
    _ = ENNReal.ofReal (Real.exp e) * ∫⁻ x, ENNReal.ofReal (Real.exp (c * ‖x‖ ^ 2)) ∂gamma0 d :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.exp e * ((3 / 4) / (3 / 4 - c)) ^ ((d : ℝ) / 2)) := by
        rw [lintegral_exp_sq_gamma0 d hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem rpow_half_le_exp {r κ : ℝ} (hr : 0 ≤ r) (h : r ≤ Real.exp κ) (d : ℕ) :
    r ^ ((d : ℝ) / 2) ≤ Real.exp (κ * ((d : ℝ) / 2)) := by
  rw [Real.exp_mul]
  exact Real.rpow_le_rpow hr h (by positivity)

/-- The radial window on which the cutoff equals one. -/
def window (d : ℕ) : Set (Point d) := {x | ‖x‖ / Real.sqrt d ∈ Set.Icc (7 / 10 : ℝ) (19 / 20)}

theorem measurableSet_window (d : ℕ) : MeasurableSet (window d) :=
  (measurable_norm.div_const _) measurableSet_Icc

theorem window_compl_subset (d : ℕ) (hd : 1 ≤ d) :
    (window d)ᶜ ⊆ {x : Point d | 0 ≤ 1 / 10 * ‖x‖ ^ 2 + -(361 / 4000 * (d : ℝ))} ∪
      {x : Point d | 0 ≤ -(3 / 20) * ‖x‖ ^ 2 + 147 / 2000 * (d : ℝ)} := by
  intro x hx
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hss : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd0.le
  have hn : 0 ≤ ‖x‖ := norm_nonneg x
  by_cases h1 : 7 / 10 ≤ ‖x‖ / Real.sqrt d
  · have h2 : ¬‖x‖ / Real.sqrt d ≤ 19 / 20 := fun h2 => hx ⟨h1, h2⟩
    rw [not_le, lt_div_iff₀ hs] at h2
    left
    show 0 ≤ 1 / 10 * ‖x‖ ^ 2 + -(361 / 4000 * (d : ℝ))
    nlinarith
  · rw [not_le, div_lt_iff₀ hs] at h1
    right
    show 0 ≤ -(3 / 20) * ‖x‖ ^ 2 + 147 / 2000 * (d : ℝ)
    nlinarith

theorem gamma0_window_compl (d : ℕ) (hd : 1 ≤ d) :
    (gamma0 d).real (window d)ᶜ ≤ 2 * Real.exp (-(d : ℝ) / 110) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hup : Real.exp (-(361 / 4000 * (d : ℝ))) *
      ((3 / 4) / (3 / 4 - 1 / 10)) ^ ((d : ℝ) / 2) ≤ Real.exp (-(d : ℝ) / 110) := by
    have h1 : ((3 : ℝ) / 4) / (3 / 4 - 1 / 10) ≤ Real.exp (2 / 13) := by
      have := Real.add_one_le_exp (2 / 13 : ℝ)
      norm_num at this ⊢
      linarith
    have h2 := rpow_half_le_exp (by norm_num) h1 d
    calc Real.exp (-(361 / 4000 * (d : ℝ))) * ((3 / 4) / (3 / 4 - 1 / 10)) ^ ((d : ℝ) / 2)
        ≤ Real.exp (-(361 / 4000 * (d : ℝ))) * Real.exp (2 / 13 * ((d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (-(361 / 4000 * (d : ℝ)) + 2 / 13 * ((d : ℝ) / 2)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(d : ℝ) / 110) := Real.exp_le_exp.mpr (by linarith)
  have hlo : Real.exp (147 / 2000 * (d : ℝ)) *
      ((3 / 4) / (3 / 4 - -(3 / 20))) ^ ((d : ℝ) / 2) ≤ Real.exp (-(d : ℝ) / 110) := by
    have h1 : ((3 : ℝ) / 4) / (3 / 4 - -(3 / 20)) ≤ Real.exp (-(1 / 6)) := by
      have := Real.add_one_le_exp (-(1 / 6) : ℝ)
      norm_num at this ⊢
      linarith
    have h2 := rpow_half_le_exp (by norm_num) h1 d
    calc Real.exp (147 / 2000 * (d : ℝ)) * ((3 / 4) / (3 / 4 - -(3 / 20))) ^ ((d : ℝ) / 2)
        ≤ Real.exp (147 / 2000 * (d : ℝ)) * Real.exp (-(1 / 6) * ((d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (147 / 2000 * (d : ℝ) + -(1 / 6) * ((d : ℝ) / 2)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(d : ℝ) / 110) := Real.exp_le_exp.mpr (by linarith)
  have hmeas : gamma0 d (window d)ᶜ ≤ ENNReal.ofReal (2 * Real.exp (-(d : ℝ) / 110)) := by
    calc gamma0 d (window d)ᶜ
        ≤ gamma0 d ({x : Point d | 0 ≤ 1 / 10 * ‖x‖ ^ 2 + -(361 / 4000 * (d : ℝ))} ∪
            {x : Point d | 0 ≤ -(3 / 20) * ‖x‖ ^ 2 + 147 / 2000 * (d : ℝ)}) :=
          measure_mono (window_compl_subset d hd)
      _ ≤ gamma0 d {x : Point d | 0 ≤ 1 / 10 * ‖x‖ ^ 2 + -(361 / 4000 * (d : ℝ))} +
            gamma0 d {x : Point d | 0 ≤ -(3 / 20) * ‖x‖ ^ 2 + 147 / 2000 * (d : ℝ)} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-(d : ℝ) / 110)) + ENNReal.ofReal (Real.exp (-(d : ℝ) / 110)) :=
          add_le_add
            ((gamma0_chernoff d (by norm_num) _).trans (ENNReal.ofReal_le_ofReal hup))
            ((gamma0_chernoff d (by norm_num) _).trans (ENNReal.ofReal_le_ofReal hlo))
      _ = ENNReal.ofReal (2 * Real.exp (-(d : ℝ) / 110)) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas

/-! ## The latitude and its density -/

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

theorem integral_latDensity {d : ℕ} {u : Point d}
    (hmap : (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)))
    (hqn : ∀ s, 0 ≤ latDensity d s) : ∫ s, latDensity d s = 1 := by
  have := gamma0_isProbabilityMeasure d
  have h := integral_comp_lat hmap hqn (f := fun _ => (1 : ℝ)) measurable_const
  rw [integral_const, probReal_univ, one_smul] at h
  simpa using h.symm

/-! ## The integrand on the latitude side -/

/-- The integrand `1_{|s| ≥ t} e^{h_t(s)}`. -/
noncomputable def capF (ϱ : ℝ → ℝ) (t s : ℝ) : ℝ := if t ≤ |s| then Real.exp (hinge ϱ t s) else 0

theorem measurable_capF {ϱ : ℝ → ℝ} {t : ℝ} (hcont : Continuous (hinge ϱ t)) :
    Measurable (capF ϱ t) := by
  unfold capF
  exact Measurable.ite (measurableSet_le measurable_const measurable_abs)
    (Real.measurable_exp.comp hcont.measurable) measurable_const

theorem capF_nonneg (ϱ : ℝ → ℝ) (t s : ℝ) : 0 ≤ capF ϱ t s := by
  unfold capF
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_refl 0

theorem capF_le {ϱ : ℝ → ℝ} {t : ℝ} (hh : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2)
    (s : ℝ) : capF ϱ t s ≤ Real.exp (4 * t ^ 2) := by
  unfold capF
  split_ifs
  · exact Real.exp_le_exp.mpr (hh s).2
  · exact (Real.exp_pos _).le

/-- On `t ≤ |s| ≤ 3t` the tilted latitude density dominates a translate of the Gaussian
density. -/
theorem capF_mul_ge_of_mem {ϱ : ℝ → ℝ} {t : ℝ} {d : ℕ}
    (hsharp : ∀ s, |hinge ϱ t s - sharpHinge t s| ≤ 2 * eta)
    (hlow : ∀ s, |s| ≤ 3 * t → 0.99 * phi s ≤ latDensity d s) {s : ℝ}
    (h1 : t ≤ |s|) (h2 : |s| ≤ 3 * t) :
    0.99 * Real.exp (-(2 * eta)) * (Real.exp (2 * t * (|s| - t)) * phi s) ≤
      capF ϱ t s * latDensity d s := by
  have hs : sharpHinge t s = 2 * t * (|s| - t) := by
    unfold sharpHinge
    rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
  have hh : 2 * t * (|s| - t) + -(2 * eta) ≤ hinge ϱ t s := by
    have := (abs_le.mp (hsharp s)).1
    linarith
  have he : Real.exp (-(2 * eta)) * Real.exp (2 * t * (|s| - t)) ≤ Real.exp (hinge ϱ t s) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hq := hlow s h2
  have hp := phi_nonneg s
  have hF : capF ϱ t s = Real.exp (hinge ϱ t s) := by
    unfold capF
    rw [if_pos h1]
  rw [hF]
  calc 0.99 * Real.exp (-(2 * eta)) * (Real.exp (2 * t * (|s| - t)) * phi s)
      = Real.exp (-(2 * eta)) * Real.exp (2 * t * (|s| - t)) * (0.99 * phi s) := by ring
    _ ≤ Real.exp (hinge ϱ t s) * latDensity d s :=
        mul_le_mul he hq (by positivity) (Real.exp_pos _).le

theorem capF_mul_ge {ϱ : ℝ → ℝ} {t : ℝ} (ht : 0 < t) {d : ℕ}
    (hsharp : ∀ s, |hinge ϱ t s - sharpHinge t s| ≤ 2 * eta)
    (hqn : ∀ s, 0 ≤ latDensity d s)
    (hlow : ∀ s, |s| ≤ 3 * t → 0.99 * phi s ≤ latDensity d s) (s : ℝ) :
    0.99 * Real.exp (-(2 * eta)) * (psi t (s - 2 * t) + psi t (s + 2 * t)) ≤
      capF ϱ t s * latDensity d s := by
  have hc : (0 : ℝ) ≤ 0.99 * Real.exp (-(2 * eta)) := by positivity
  have hR : 0 ≤ capF ϱ t s * latDensity d s := mul_nonneg (capF_nonneg ϱ t s) (hqn s)
  have hm := psi_le ht.le (s - 2 * t)
  have hp := psi_le ht.le (s + 2 * t)
  by_cases hA : |s - 2 * t| ≤ t
  · -- `t ≤ s ≤ 3t`
    have hs := abs_le.mp hA
    have hs0 : 0 ≤ s := by linarith
    have hB : ¬|s + 2 * t| ≤ t := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [if_pos hA] at hm
    rw [if_neg hB] at hp
    have habs : |s| = s := abs_of_nonneg hs0
    have key := capF_mul_ge_of_mem (ϱ := ϱ) hsharp hlow (s := s) (by rw [habs]; linarith)
      (by rw [habs]; linarith)
    have e : Real.exp (2 * t * (|s| - t)) * phi s = phi (s - 2 * t) := by
      rw [habs, ← tilt_phi (2 * t) s]
      congr 2
      ring
    rw [e] at key
    calc 0.99 * Real.exp (-(2 * eta)) * (psi t (s - 2 * t) + psi t (s + 2 * t))
        ≤ 0.99 * Real.exp (-(2 * eta)) * phi (s - 2 * t) :=
          mul_le_mul_of_nonneg_left (by linarith) hc
      _ ≤ capF ϱ t s * latDensity d s := key
  · rw [if_neg hA] at hm
    by_cases hB : |s + 2 * t| ≤ t
    · -- `-3t ≤ s ≤ -t`
      have hs := abs_le.mp hB
      have hs0 : s ≤ 0 := by linarith
      rw [if_pos hB] at hp
      have habs : |s| = -s := abs_of_nonpos hs0
      have key := capF_mul_ge_of_mem (ϱ := ϱ) hsharp hlow (s := s) (by rw [habs]; linarith)
        (by rw [habs]; linarith)
      have e : Real.exp (2 * t * (|s| - t)) * phi s = phi (s + 2 * t) := by
        have h := tilt_phi (-(2 * t)) s
        rw [sub_neg_eq_add] at h
        rw [habs, ← h]
        congr 2
        ring
      rw [e] at key
      calc 0.99 * Real.exp (-(2 * eta)) * (psi t (s - 2 * t) + psi t (s + 2 * t))
          ≤ 0.99 * Real.exp (-(2 * eta)) * phi (s + 2 * t) :=
            mul_le_mul_of_nonneg_left (by linarith) hc
        _ ≤ capF ϱ t s * latDensity d s := key
    · rw [if_neg hB] at hp
      calc 0.99 * Real.exp (-(2 * eta)) * (psi t (s - 2 * t) + psi t (s + 2 * t))
          ≤ 0.99 * Real.exp (-(2 * eta)) * 0 := mul_le_mul_of_nonneg_left (by linarith) hc
        _ = 0 := mul_zero _
        _ ≤ capF ϱ t s * latDensity d s := hR

/-- The mass of the caps under the tilted latitude law. -/
theorem integral_capF_ge {ϱ : ℝ → ℝ} {t : ℝ} (ht : 0 < t) {d : ℕ} {u : Point d}
    (hcont : Continuous (hinge ϱ t))
    (hh : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2)
    (hsharp : ∀ s, |hinge ϱ t s - sharpHinge t s| ≤ 2 * eta)
    (hmap : (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)))
    (hqn : ∀ s, 0 ≤ latDensity d s)
    (hlow : ∀ s, |s| ≤ 3 * t → 0.99 * phi s ≤ latDensity d s) :
    0.99 * Real.exp (-(2 * eta)) * (2 * (1 - 2 * Real.exp (-t ^ 2 / 2))) ≤
      ∫ x, capF ϱ t (lat d u x) ∂gamma0 d := by
  have hqI : Integrable (latDensity d) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_latDensity hmap hqn]
    exact one_ne_zero
  have hFI : Integrable (fun s => capF ϱ t s * latDensity d s) := by
    refine (hqI.const_mul (Real.exp (4 * t ^ 2))).mono'
      ((measurable_capF hcont).mul (measurable_latDensity d)).aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (capF_nonneg ϱ t s) (hqn s))]
    exact mul_le_mul_of_nonneg_right (capF_le hh s) (hqn s)
  have h1 : Integrable (fun s => psi t (s - 2 * t)) := (integrable_psi t).comp_sub_right (2 * t)
  have h2 : Integrable (fun s => psi t (s + 2 * t)) := (integrable_psi t).comp_add_right (2 * t)
  have hGI : Integrable
      (fun s => 0.99 * Real.exp (-(2 * eta)) * (psi t (s - 2 * t) + psi t (s + 2 * t))) :=
    (h1.add h2).const_mul _
  have hG : ∫ s, 0.99 * Real.exp (-(2 * eta)) * (psi t (s - 2 * t) + psi t (s + 2 * t)) =
      0.99 * Real.exp (-(2 * eta)) * (2 * (1 - 2 * Real.exp (-t ^ 2 / 2))) := by
    rw [integral_const_mul, integral_add h1 h2, integral_sub_right_eq_self (psi t) (2 * t),
      integral_add_right_eq_self (psi t) (2 * t), integral_psi]
    ring
  rw [integral_comp_lat hmap hqn (measurable_capF hcont), ← hG]
  exact integral_mono hGI hFI fun s => capF_mul_ge ht hsharp hqn hlow s

/-! ## The cap test under the target -/

theorem measurable_capBump {ϱ χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {t : ℝ} {d : ℕ} {u : Point d}
    (hcont : Continuous (hinge ϱ t)) : Measurable (capBump ϱ χ d t u) := by
  unfold capBump
  exact (hχ.smooth.continuous.measurable.comp (measurable_norm.div_const _)).mul
    (hcont.measurable.comp (measurable_lat d u))

theorem measurableSet_capSet (d : ℕ) (t : ℝ) (u : Point d) : MeasurableSet (capSet d t u) :=
  measurableSet_le measurable_const (measurable_abs.comp (measurable_lat d u))

theorem integrable_exp_capBump {ϱ χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {t : ℝ} {d : ℕ}
    {u : Point d} (hcont : Continuous (hinge ϱ t))
    (hh : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2) :
    Integrable (fun x => Real.exp (capBump ϱ χ d t u x)) (gamma0 d) := by
  have := gamma0_isProbabilityMeasure d
  refine Integrable.of_bound
    (Real.measurable_exp.comp (measurable_capBump hχ hcont)).aestronglyMeasurable
    (Real.exp (4 * t ^ 2)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  unfold capBump
  exact le_trans (mul_le_of_le_one_left (hh _).1 (hχ.range _).2) (hh _).2

/-- The `π_u`-measure of a measurable set as an integral against `γ_0`. -/
theorem capPi_real_eq {ϱ χ : ℝ → ℝ} {t : ℝ} {d : ℕ} {u : Point d}
    (hI : Integrable (fun x => Real.exp (capBump ϱ χ d t u x)) (gamma0 d))
    (hZ : 0 < capZ ϱ χ d t u) {S : Set (Point d)} (hS : MeasurableSet S) :
    (capPi ϱ χ d t u).real S =
      (∫ x, S.indicator (fun x => Real.exp (capBump ϱ χ d t u x)) x ∂gamma0 d) /
        capZ ϱ χ d t u := by
  have hnn : ∀ x, 0 ≤ Real.exp (capBump ϱ χ d t u x) / capZ ϱ χ d t u :=
    fun x => (div_pos (Real.exp_pos _) hZ).le
  unfold capPi
  rw [measureReal_def, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal (hI.div_const _).restrict (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn), integral_div, integral_indicator hS]

/-- The pointwise comparison: on the radial window the perturbation is `h_t(s_u)`, and off the
window the integrand of the latitude side is at most `e^{4t²}`. -/
theorem pointwise_ge {ϱ χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {t : ℝ} {d : ℕ} {u : Point d}
    (hh : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2) (x : Point d) :
    capF ϱ t (lat d u x) - Real.exp (4 * t ^ 2) * (window d)ᶜ.indicator 1 x ≤
      (capSet d t u).indicator (fun x => Real.exp (capBump ϱ χ d t u x)) x := by
  by_cases hx : x ∈ window d
  · have h1 : capBump ϱ χ d t u x = hinge ϱ t (lat d u x) := by
      unfold capBump
      rw [hχ.one _ hx, one_mul]
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), mul_zero, sub_zero]
    unfold capF
    by_cases hs : t ≤ |lat d u x|
    · rw [if_pos hs, Set.indicator_of_mem (show x ∈ capSet d t u from hs), h1]
    · rw [if_neg hs, Set.indicator_of_notMem (show x ∉ capSet d t u from hs)]
  · rw [Set.indicator_of_mem (Set.mem_compl hx), Pi.one_apply, mul_one]
    have h1 := capF_le hh (lat d u x)
    have h2 : 0 ≤ (capSet d t u).indicator (fun x => Real.exp (capBump ϱ χ d t u x)) x :=
      Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x
    linarith

/-- The mass of the acceptance region under `e^{b_u} γ_0`. -/
theorem integral_indicator_ge {ϱ χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {t : ℝ} (ht : 0 < t) {d : ℕ}
    (hd : 2 ≤ d) {u : Point d} (hcont : Continuous (hinge ϱ t))
    (hh : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2)
    (hsharp : ∀ s, |hinge ϱ t s - sharpHinge t s| ≤ 2 * eta)
    (hmap : (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)))
    (hlow : ∀ s, |s| ≤ 3 * t → 0.99 * phi s ≤ latDensity d s) :
    0.99 * Real.exp (-(2 * eta)) * (2 * (1 - 2 * Real.exp (-t ^ 2 / 2))) -
        Real.exp (4 * t ^ 2) * (2 * Real.exp (-(d : ℝ) / 110)) ≤
      ∫ x, (capSet d t u).indicator (fun x => Real.exp (capBump ϱ χ d t u x)) x ∂gamma0 d := by
  have := gamma0_isProbabilityMeasure d
  have hqn : ∀ s, 0 ≤ latDensity d s := latDensity_nonneg hd
  have hI1 : Integrable (fun x => capF ϱ t (lat d u x)) (gamma0 d) := by
    refine Integrable.of_bound
      ((measurable_capF hcont).comp (measurable_lat d u)).aestronglyMeasurable
      (Real.exp (4 * t ^ 2)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (capF_nonneg ϱ t _)]
    exact capF_le hh _
  have hI2 : Integrable (fun x => Real.exp (4 * t ^ 2) * (window d)ᶜ.indicator (1 : Point d → ℝ) x)
      (gamma0 d) :=
    ((integrable_const (1 : ℝ)).indicator (measurableSet_window d).compl).const_mul _
  have hI3 : Integrable
      (fun x => (capSet d t u).indicator (fun x => Real.exp (capBump ϱ χ d t u x)) x)
      (gamma0 d) :=
    (integrable_exp_capBump hχ hcont hh).indicator (measurableSet_capSet d t u)
  have hw : ∫ x, Real.exp (4 * t ^ 2) * (window d)ᶜ.indicator (1 : Point d → ℝ) x ∂gamma0 d =
      Real.exp (4 * t ^ 2) * (gamma0 d).real (window d)ᶜ := by
    rw [integral_const_mul, integral_indicator_one (measurableSet_window d).compl]
  have hrad := gamma0_window_compl d (by omega)
  calc 0.99 * Real.exp (-(2 * eta)) * (2 * (1 - 2 * Real.exp (-t ^ 2 / 2))) -
        Real.exp (4 * t ^ 2) * (2 * Real.exp (-(d : ℝ) / 110))
      ≤ ∫ x, capF ϱ t (lat d u x) ∂gamma0 d -
          Real.exp (4 * t ^ 2) * (gamma0 d).real (window d)ᶜ :=
        sub_le_sub (integral_capF_ge ht hcont hh hsharp hmap hqn hlow)
          (mul_le_mul_of_nonneg_left hrad (Real.exp_pos _).le)
    _ = ∫ x, (capF ϱ t (lat d u x) -
          Real.exp (4 * t ^ 2) * (window d)ᶜ.indicator (1 : Point d → ℝ) x) ∂gamma0 d := by
        rw [integral_sub hI1 hI2, hw]
    _ ≤ ∫ x, (capSet d t u).indicator (fun x => Real.exp (capBump ϱ χ d t u x)) x ∂gamma0 d :=
        integral_mono (hI1.sub hI2) hI3 fun x => pointwise_ge hχ hh x

/-- The numerical inequality behind the constant `0.55`. -/
theorem numeric {t : ℝ} (ht : 4 ≤ t) {y : ℝ} (hy : 110 * t ^ 4 ≤ y) :
    (1.705 : ℝ) < 0.99 * Real.exp (-(2 * eta)) * (2 * (1 - 2 * Real.exp (-t ^ 2 / 2))) -
      Real.exp (4 * t ^ 2) * (2 * Real.exp (-y / 110)) := by
  have ht2 : (16 : ℝ) ≤ t ^ 2 := by nlinarith
  have h1 : (0.998 : ℝ) ≤ Real.exp (-(2 * eta)) := by
    have := Real.add_one_le_exp (-(2 * eta))
    unfold eta at this ⊢
    linarith
  have h8 : (41 : ℝ) ≤ Real.exp 8 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 8 by norm_num)
    linarith
  have h2 : Real.exp (-t ^ 2 / 2) ≤ 1 / 41 := by
    have ha : Real.exp (-t ^ 2 / 2) ≤ Real.exp (-8) := Real.exp_le_exp.mpr (by linarith)
    have hb : Real.exp (-8) * Real.exp 8 = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hc : 0 < Real.exp (-8) := Real.exp_pos _
    have hd : Real.exp (-8) ≤ 1 / 41 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    linarith
  have h2' : 0 < Real.exp (-t ^ 2 / 2) := Real.exp_pos _
  have h3 : Real.exp (4 * t ^ 2) * Real.exp (-y / 110) ≤ 1 / 193 := by
    have hsq : 0 ≤ (t ^ 2 - 16) * (t ^ 2 + 12) :=
      mul_nonneg (sub_nonneg.mpr ht2) (by positivity)
    have ha : 4 * t ^ 2 + -y / 110 ≤ -192 := by nlinarith
    have hb : Real.exp (4 * t ^ 2) * Real.exp (-y / 110) ≤ Real.exp (-192) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr ha
    have hc : (193 : ℝ) ≤ Real.exp 192 := by
      have := Real.add_one_le_exp (192 : ℝ)
      linarith
    have hd : Real.exp (-192) * Real.exp 192 = 1 := by
      rw [← Real.exp_add]
      norm_num
    have he : 0 < Real.exp (-192) := Real.exp_pos _
    have hf : Real.exp (-192) ≤ 1 / 193 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    linarith
  have h4 : (0.998 : ℝ) * (2 * (1 - 2 * (1 / 41))) ≤
      Real.exp (-(2 * eta)) * (2 * (1 - 2 * Real.exp (-t ^ 2 / 2))) :=
    mul_le_mul h1 (by linarith) (by norm_num) (Real.exp_pos _).le
  nlinarith

/-- Proposition 8.9 for one triple `(t, d, u)`. -/
theorem main_step {ϱ χ : ℝ → ℝ} (hχ : IsRadialCutoff χ) {t : ℝ} (ht : 4 ≤ t) {d : ℕ}
    (hd : 110 * t ^ 4 ≤ (d : ℝ)) {u : Point d} (hcont : Continuous (hinge ϱ t))
    (hh : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2)
    (hsharp : ∀ s, |hinge ϱ t s - sharpHinge t s| ≤ 2 * eta)
    (hmap : (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)))
    (hlow : ∀ s, |s| ≤ 3 * t → 0.99 * phi s ≤ latDensity d s)
    (hZ : 1 ≤ capZ ϱ χ d t u ∧ capZ ϱ χ d t u ≤ 3.1) :
    0.55 < (capPi ϱ χ d t u).real (capSet d t u) := by
  have hZ0 : 0 < capZ ϱ χ d t u := lt_of_lt_of_le one_pos hZ.1
  have hd2 : 2 ≤ d := by
    have h1 : (256 : ℝ) ≤ t ^ 4 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) ht 4
      norm_num at h
      exact h
    have h2 : (2 : ℝ) ≤ d := by linarith
    exact_mod_cast h2
  have hlb := integral_indicator_ge hχ (by linarith : (0 : ℝ) < t) hd2 hcont hh hsharp hmap hlow
  have hnum := numeric ht hd
  rw [capPi_real_eq (integrable_exp_capBump hχ hcont hh) hZ0 (measurableSet_capSet d t u),
    lt_div_iff₀ hZ0]
  calc 0.55 * capZ ϱ χ d t u ≤ 0.55 * 3.1 := mul_le_mul_of_nonneg_left hZ.2 (by norm_num)
    _ = 1.705 := by norm_num
    _ < _ := hnum
    _ ≤ _ := hlb

end SampQueryLB.LSISampling.TargetTest

open SampQueryLB.LSISampling SampQueryLB.LSISampling.TargetTest

theorem solution (ϱ χ : ℝ → ℝ) (hϱ : IsMollifier ϱ) (hχ : IsRadialCutoff χ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ u : Point d, ‖u‖ = 1 →
        0.55 < (capPi ϱ χ d t u).real (capSet d t u) := by
  obtain ⟨C, -, h82⟩ := lemma_8_2 ϱ hϱ
  obtain ⟨D5, -, cm, -, cp, -, h85⟩ := lemma_8_5
  obtain ⟨D6, -, h86⟩ := lemma_8_6 ϱ χ hϱ hχ
  refine ⟨max (max D5 D6) 110, lt_max_of_lt_right (by norm_num), fun t ht d hd u hu => ?_⟩
  have ht0 : (0 : ℝ) ≤ t ^ 4 := by positivity
  have hd5 : D5 * t ^ 4 ≤ (d : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left D5 D6) (le_max_left _ _)) ht0) hd
  have hd6 : D6 * t ^ 4 ≤ (d : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_right D5 D6) (le_max_left _ _)) ht0) hd
  have hd0 : 110 * t ^ 4 ≤ (d : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht0) hd
  obtain ⟨hc, -, hrange, -, -, -, hsharp, -, -⟩ := h82 t ht
  obtain ⟨hmap, -, hdens, -, -⟩ := h85 t ht d hd5 u hu
  exact main_step hχ ht hd0 hc.continuous hrange hsharp hmap (fun s hs => (hdens s hs).1)
    ((h86 t ht d hd6).2 u hu).1
