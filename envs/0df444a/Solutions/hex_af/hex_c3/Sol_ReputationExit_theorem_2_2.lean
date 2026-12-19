-- Prove2me | solution 2 for ReputationExit.theorem_2
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:08:10.26282+00:00
-- url     : https://prove2.me/submissions/0bb4f51e-8bd2-4ba2-87a2-1c67c07587ed

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Theorems.hex_bb.hex_16.Thm_ReputationExit_cutoff_threshold
import Theorems.hex_7f.hex_37.Thm_ReputationExit_gain_cutoff_monotone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Asymptotics.Lemmas
import Theorems.hex_79.hex_77.Thm_ReputationExit_assumption_3_comparable_noise
import Theorems.hex_da.hex_9c.Thm_ReputationExit_single_crossing_quantitative
import Theorems.hex_5f.hex_c5.Thm_ReputationExit_footnote_22_limit_value_increasing
import Theorems.hex_3b.hex_d0.Thm_ReputationExit_nash_survival_upper
import Theorems.hex_c6.hex_62.Thm_ReputationExit_nash_survival_risk_dominant
import Theorems.hex_70.hex_3a.Thm_ReputationExit_regime_nash_nonempty
import Theorems.hex_e0.hex_91.Thm_ReputationExit_signal_dominance_small_noise
import Theorems.hex_30.hex_7d.Thm_ReputationExit_commitment_set_nonempty_of_band_crossing
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Theorems.hex_4c.hex_35.Thm_ReputationExit_commitment_set_converges_unique_maximizer
import Theorems.hex_1f.hex_71.Thm_ReputationExit_comb_gain_crossing_failure
import Theorems.hex_d9.hex_5b.Thm_ReputationExit_theorem_2_markov_pooling
import Theorems.hex_32.hex_40.Thm_ReputationExit_theorem_2_markov_gap_of_sign_changes

set_option autoImplicit false
set_option maxHeartbeats 1000000



/-!
# Analytic estimates for first-order dominance with non-log-concave noise

Priors `p` with a log-derivative bound `|p'| ≤ (S + g) p`, `g ≥ 0` integrable, and noise `q` squeezed
between multiples of `exp (-|e|)`.
-/

namespace ReputationExit.FX

open MeasureTheory Set Filter Topology Real

noncomputable section

section ratio

variable {p p' g : ℝ → ℝ} {S G0 : ℝ}

lemma p'_meas (hpd : ∀ t, HasDerivAt p (p' t) t) : Measurable p' := by
  have : deriv p = p' := funext fun t => (hpd t).deriv
  rw [← this]; exact measurable_deriv p

/-- Ratio bound from the log-derivative bound. -/
lemma ratio_le (hpd : ∀ t, HasDerivAt p (p' t) t) (hp : ∀ t, 0 < p t) (hg : ∀ t, 0 ≤ g t)
    (hgi : Integrable g) (hG : ∫ t, g t ≤ G0)
    (hb : ∀ t, |p' t| ≤ (S + g t) * p t) (t θ : ℝ) :
    p t ≤ p θ * exp (S * |t - θ| + G0) := by
  have hlog : ∀ x ∈ uIcc θ t, HasDerivAt (fun y => Real.log (p y)) (p' x / p x) x :=
    fun x _ => (hpd x).log (hp x).ne'
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have hfm : AEStronglyMeasurable (fun x => p' x / p x) volume :=
    ((p'_meas hpd).div hpc.measurable).aestronglyMeasurable
  have hbd : ∀ x, ‖p' x / p x‖ ≤ S + g x := by
    intro x
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hp x), div_le_iff₀ (hp x)]
    exact hb x
  have : IsFiniteMeasure (volume.restrict (uIoc θ t)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hSg : Integrable (fun x => S + g x) (volume.restrict (uIoc θ t)) :=
    (integrable_const S).add hgi.integrableOn
  have hint : IntervalIntegrable (fun x => p' x / p x) volume θ t := by
    rw [intervalIntegrable_iff]
    exact Integrable.mono' hSg hfm.restrict (Eventually.of_forall hbd)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog hint
  have h1 : Real.log (p t) - Real.log (p θ) ≤ S * |t - θ| + G0 := by
    rw [← hftc]
    calc (∫ x in θ..t, p' x / p x) ≤ ‖∫ x in θ..t, p' x / p x‖ := le_abs_self _
      _ ≤ ∫ x in uIoc θ t, ‖p' x / p x‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ x in uIoc θ t, (S + g x) := by
          refine setIntegral_mono_on ?_ hSg measurableSet_uIoc (fun x _ => hbd x)
          exact Integrable.mono' hSg (hfm.norm.restrict) (Eventually.of_forall fun x => by
            rw [norm_norm]; exact hbd x)
      _ = S * |t - θ| + ∫ x in uIoc θ t, g x := by
          rw [integral_add (integrable_const S) hgi.integrableOn, setIntegral_const,
            measureReal_def, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul,
            mul_comm]
      _ ≤ S * |t - θ| + G0 := by
          have := setIntegral_le_integral (s := uIoc θ t) hgi (Eventually.of_forall hg)
          linarith
  have h2 : Real.log (p t) ≤ Real.log (p θ) + (S * |t - θ| + G0) := by linarith
  calc p t = exp (Real.log (p t)) := (exp_log (hp t)).symm
    _ ≤ exp (Real.log (p θ) + (S * |t - θ| + G0)) := exp_le_exp.2 h2
    _ = p θ * exp (S * |t - θ| + G0) := by rw [exp_add, exp_log (hp θ)]

end ratio

section est

variable {p q : ℝ → ℝ} {S G0 c1 c2 ς : ℝ}

/-- Posterior mass below `θ` (unnormalized). -/
def NN (p q : ℝ → ℝ) (ς x θ : ℝ) : ℝ := ∫ t in Iic θ, p t * q ((x - t) / ς)
/-- Posterior mass above `θ` (unnormalized). -/
def UU (p q : ℝ → ℝ) (ς x θ : ℝ) : ℝ := ∫ t in Ioi θ, p t * q ((x - t) / ς)
/-- Total posterior mass (unnormalized). -/
def ZZ (p q : ℝ → ℝ) (ς x : ℝ) : ℝ := ∫ t, p t * q ((x - t) / ς)

lemma exp_tail_Iic {a : ℝ} (ha : 0 < a) (θ K : ℝ) :
    ∫ t in Iic θ, K * exp (a * (t - θ)) = K / a := by
  have : (fun t => K * exp (a * (t - θ))) = fun t => (K * exp (-(a * θ))) * exp (a * t) := by
    funext t; rw [mul_assoc, ← exp_add]; ring_nf
  rw [this, integral_const_mul, integral_exp_mul_Iic ha, mul_div_assoc', mul_assoc, ← exp_add]
  simp

lemma exp_tail_Ioi {a : ℝ} (ha : 0 < a) (θ K : ℝ) :
    ∫ t in Ioi θ, K * exp (-(a * (t - θ))) = K / a := by
  have : (fun t => K * exp (-(a * (t - θ)))) = fun t => (K * exp (a * θ)) * exp ((-a) * t) := by
    funext t; rw [mul_assoc, ← exp_add]; ring_nf
  rw [this, integral_const_mul, integral_exp_mul_Ioi (by linarith), neg_div_neg_eq]
  have h : exp (a * θ) * exp (-a * θ) = 1 := by rw [← exp_add]; simp
  calc K * exp (a * θ) * (exp (-a * θ) / a) = K * (exp (a * θ) * exp (-a * θ)) / a := by ring
    _ = K / a := by rw [h, mul_one]

lemma exp_tail_Iic_int {a : ℝ} (ha : 0 < a) (θ K : ℝ) :
    IntegrableOn (fun t => K * exp (a * (t - θ))) (Iic θ) := by
  have : (fun t => K * exp (a * (t - θ))) = fun t => (K * exp (-(a * θ))) * exp (a * t) := by
    funext t; rw [mul_assoc, ← exp_add]; ring_nf
  rw [this]; exact (integrableOn_exp_mul_Iic ha θ).const_mul _

lemma exp_tail_Ioi_int {a : ℝ} (ha : 0 < a) (θ K : ℝ) :
    IntegrableOn (fun t => K * exp (-(a * (t - θ)))) (Ioi θ) := by
  have : (fun t => K * exp (-(a * (t - θ)))) = fun t => (K * exp (a * θ)) * exp ((-a) * t) := by
    funext t; rw [mul_assoc, ← exp_add]; ring_nf
  rw [this]; exact (integrableOn_exp_mul_Ioi (by linarith) θ).const_mul _

variable (hp : ∀ t, 0 < p t) (hpi : Integrable p)
  (hqc : Continuous q) (hc1 : 0 < c1)
  (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))
  (hrat : ∀ t θ, p t ≤ p θ * exp (S * |t - θ| + G0))
  (hς : 0 < ς) (hS : 0 ≤ S) (hSς : S * ς ≤ 1 / 4)

include hc1 hlo in
lemma q_pos (e : ℝ) : 0 < q e := lt_of_lt_of_le (by positivity) (hlo e)

include hc1 hlo hhi in
lemma c2_pos : 0 < c2 := by
  have h := (hlo 0).trans (hhi 0)
  have h1 : 0 < c1 * exp (-|(0:ℝ)|) := by positivity
  exact pos_of_mul_pos_left (lt_of_lt_of_le h1 h) (exp_pos _).le

include hc1 hlo hhi in
lemma q_le (e : ℝ) : q e ≤ c2 :=
  (hhi e).trans (by
    have := c2_pos hc1 hlo hhi
    exact (mul_le_iff_le_one_right this).2 (exp_le_one_iff.2 (by simp [abs_nonneg])))

include hqc hpi hc1 hlo hhi in
lemma pq_int (x : ℝ) : Integrable (fun t => p t * q ((x - t) / ς)) := by
  refine hpi.mul_bdd (c := c2) ?_ (Eventually.of_forall fun t => ?_)
  · exact (hqc.comp ((continuous_const.sub continuous_id).div_const _)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (q_pos hc1 hlo _)]; exact q_le hc1 hlo hhi _

include hp hqc hpi hc1 hlo hhi hrat hς hSς in
/-- Mass below `θ` when `θ ≤ x`. -/
lemma NN_le {x θ : ℝ} (hθ : θ ≤ x) :
    NN p q ς x θ ≤ 4 / 3 * ς * (p θ * exp G0 * c2 * exp (-((x - θ) / ς))) := by
  have hc2 := c2_pos hc1 hlo hhi
  set K := p θ * exp G0 * c2 * exp (-((x - θ) / ς)) with hK
  have hK0 : 0 ≤ K := by have := hp θ; positivity
  have ha : 0 < 1 / ς - S := by
    have : S < 1 / ς := by rw [lt_div_iff₀ hς]; linarith
    linarith
  have hpt : ∀ t ∈ Iic θ, p t * q ((x - t) / ς) ≤ K * exp ((1 / ς - S) * (t - θ)) := by
    intro t ht
    have ht' : t ≤ θ := ht
    have hxt : 0 ≤ (x - t) / ς := div_nonneg (by linarith) hς.le
    have h1 := hrat t θ
    rw [abs_of_nonpos (by linarith : t - θ ≤ 0)] at h1
    have h2 := hhi ((x - t) / ς)
    rw [abs_of_nonneg hxt] at h2
    have hq0 := (q_pos hc1 hlo ((x - t) / ς)).le
    calc p t * q ((x - t) / ς) ≤ (p θ * exp (S * -(t - θ) + G0)) * (c2 * exp (-((x - t) / ς))) :=
          mul_le_mul h1 h2 hq0 (by have := hp θ; positivity)
      _ = p θ * c2 * exp (S * -(t - θ) + G0 + -((x - t) / ς)) := by
          rw [exp_add (S * -(t - θ) + G0)]; ring
      _ = p θ * c2 * exp (G0 + -((x - θ) / ς) + (1 / ς - S) * (t - θ)) := by
          congr 2; field_simp; ring
      _ = K * exp ((1 / ς - S) * (t - θ)) := by
          rw [hK, exp_add (G0 + -((x - θ) / ς)), exp_add G0]; ring
  have hle : NN p q ς x θ ≤ K / (1 / ς - S) := by
    rw [NN, ← exp_tail_Iic ha θ K]
    exact setIntegral_mono_on (pq_int hpi hqc hc1 hlo hhi x).integrableOn
      (exp_tail_Iic_int ha θ K) measurableSet_Iic hpt
  refine hle.trans ?_
  rw [div_le_iff₀ ha]
  have : 1 / ς * ς = 1 := by field_simp
  nlinarith [mul_nonneg hK0 hς.le]

include hp hqc hpi hc1 hlo hhi hrat hς hSς in
/-- Mass above `θ` when `x ≤ θ`. -/
lemma UU_le {x θ : ℝ} (hθ : x ≤ θ) :
    UU p q ς x θ ≤ 4 / 3 * ς * (p θ * exp G0 * c2 * exp (-((θ - x) / ς))) := by
  have hc2 := c2_pos hc1 hlo hhi
  set K := p θ * exp G0 * c2 * exp (-((θ - x) / ς)) with hK
  have hK0 : 0 ≤ K := by have := hp θ; positivity
  have ha : 0 < 1 / ς - S := by
    have : S < 1 / ς := by rw [lt_div_iff₀ hς]; linarith
    linarith
  have hpt : ∀ t ∈ Ioi θ, p t * q ((x - t) / ς) ≤ K * exp (-((1 / ς - S) * (t - θ))) := by
    intro t ht
    have ht' : θ < t := ht
    have hxt : (x - t) / ς ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hς.le
    have h1 := hrat t θ
    rw [abs_of_nonneg (by linarith : 0 ≤ t - θ)] at h1
    have h2 := hhi ((x - t) / ς)
    rw [abs_of_nonpos hxt] at h2
    have hq0 := (q_pos hc1 hlo ((x - t) / ς)).le
    calc p t * q ((x - t) / ς) ≤ (p θ * exp (S * (t - θ) + G0)) * (c2 * exp (-(-((x - t) / ς)))) :=
          mul_le_mul h1 h2 hq0 (by have := hp θ; positivity)
      _ = p θ * c2 * exp (S * (t - θ) + G0 + -(-((x - t) / ς))) := by
          rw [exp_add (S * (t - θ) + G0)]; ring
      _ = p θ * c2 * exp (G0 + -((θ - x) / ς) + -((1 / ς - S) * (t - θ))) := by
          congr 2; field_simp; ring
      _ = K * exp (-((1 / ς - S) * (t - θ))) := by
          rw [hK, exp_add (G0 + -((θ - x) / ς)), exp_add G0]; ring
  have hle : UU p q ς x θ ≤ K / (1 / ς - S) := by
    rw [UU, ← exp_tail_Ioi ha θ K]
    exact setIntegral_mono_on (pq_int hpi hqc hc1 hlo hhi x).integrableOn
      (exp_tail_Ioi_int ha θ K) measurableSet_Ioi hpt
  refine hle.trans ?_
  rw [div_le_iff₀ ha]
  have : 1 / ς * ς = 1 := by field_simp
  nlinarith [mul_nonneg hK0 hς.le]

include hp hc1 hlo hhi hrat hς hSς in
/-- Points below `θ ≤ x` carry at most the weight bound at `θ`. -/
lemma supA {x θ t : ℝ} (hθ : θ ≤ x) (ht : t ≤ θ) :
    p t * q ((x - t) / ς) ≤ p θ * exp G0 * c2 * exp (-((x - θ) / ς)) := by
  have hxt : 0 ≤ (x - t) / ς := div_nonneg (by linarith) hς.le
  have h1 := hrat t θ
  rw [abs_of_nonpos (by linarith : t - θ ≤ 0)] at h1
  have h2 := hhi ((x - t) / ς)
  rw [abs_of_nonneg hxt] at h2
  have hq0 := (q_pos hc1 hlo ((x - t) / ς)).le
  have hc2 := c2_pos hc1 hlo hhi
  have hex : S * -(t - θ) + G0 + -((x - t) / ς) ≤ G0 + -((x - θ) / ς) := by
    have : S * (θ - t) ≤ (θ - t) / ς := by
      rw [le_div_iff₀ hς]; nlinarith
    have e : (x - t) / ς = (x - θ) / ς + (θ - t) / ς := by field_simp; ring
    rw [e]; nlinarith
  calc p t * q ((x - t) / ς) ≤ (p θ * exp (S * -(t - θ) + G0)) * (c2 * exp (-((x - t) / ς))) :=
        mul_le_mul h1 h2 hq0 (by have := hp θ; positivity)
    _ = p θ * c2 * exp (S * -(t - θ) + G0 + -((x - t) / ς)) := by
        rw [exp_add (S * -(t - θ) + G0)]; ring
    _ ≤ p θ * c2 * exp (G0 + -((x - θ) / ς)) := by
        have := hp θ
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 hex) (by positivity)
    _ = p θ * exp G0 * c2 * exp (-((x - θ) / ς)) := by rw [exp_add]; ring

include hp hc1 hlo hhi hrat hς hSς in
/-- Points above `θ ≥ x` carry at most the weight bound at `θ`. -/
lemma supB {x θ t : ℝ} (hθ : x ≤ θ) (ht : θ ≤ t) :
    p t * q ((x - t) / ς) ≤ p θ * exp G0 * c2 * exp (-((θ - x) / ς)) := by
  have hxt : (x - t) / ς ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hς.le
  have h1 := hrat t θ
  rw [abs_of_nonneg (by linarith : 0 ≤ t - θ)] at h1
  have h2 := hhi ((x - t) / ς)
  rw [abs_of_nonpos hxt] at h2
  have hq0 := (q_pos hc1 hlo ((x - t) / ς)).le
  have hc2 := c2_pos hc1 hlo hhi
  have hex : S * (t - θ) + G0 + -(-((x - t) / ς)) ≤ G0 + -((θ - x) / ς) := by
    have : S * (t - θ) ≤ (t - θ) / ς := by
      rw [le_div_iff₀ hς]; nlinarith
    have e : -((x - t) / ς) = (θ - x) / ς + (t - θ) / ς := by field_simp; ring
    rw [neg_neg, show (x - t) / ς = -((θ - x) / ς + (t - θ) / ς) by rw [← e, neg_neg]]
    nlinarith
  calc p t * q ((x - t) / ς) ≤ (p θ * exp (S * (t - θ) + G0)) * (c2 * exp (-(-((x - t) / ς)))) :=
        mul_le_mul h1 h2 hq0 (by have := hp θ; positivity)
    _ = p θ * c2 * exp (S * (t - θ) + G0 + -(-((x - t) / ς))) := by
        rw [exp_add (S * (t - θ) + G0)]; ring
    _ ≤ p θ * c2 * exp (G0 + -((θ - x) / ς)) := by
        have := hp θ
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 hex) (by positivity)
    _ = p θ * exp G0 * c2 * exp (-((θ - x) / ς)) := by rw [exp_add]; ring

include hp hqc hpi hc1 hlo hhi hrat hς hSς hS in
/-- Every weight is controlled by the total mass. -/
lemma sup_le_ZZ (x t0 : ℝ) :
    p t0 * q ((x - t0) / ς) ≤ c2 / c1 * exp (5 / 4 + G0) / (2 * ς) * ZZ p q ς x := by
  have hc2 := c2_pos hc1 hlo hhi
  set e0 := (x - t0) / ς
  set m := p t0 * c1 * exp (-|e0|) * exp (-(5 / 4 + G0)) with hm
  have hm0 : 0 ≤ m := by have := hp t0; positivity
  have hpt : ∀ t ∈ Icc (t0 - ς) (t0 + ς), m ≤ p t * q ((x - t) / ς) := by
    intro t ht
    have hd : |t0 - t| ≤ ς := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1 := hrat t0 t
    have hSd : S * |t0 - t| ≤ 1 / 4 := le_trans (mul_le_mul_of_nonneg_left hd hS) hSς
    have hpt : p t0 * exp (-(1 / 4 + G0)) ≤ p t := by
      have : p t0 ≤ p t * exp (1 / 4 + G0) :=
        h1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (hp t).le)
      calc p t0 * exp (-(1 / 4 + G0)) ≤ p t * exp (1 / 4 + G0) * exp (-(1 / 4 + G0)) :=
            mul_le_mul_of_nonneg_right this (exp_pos _).le
        _ = p t := by rw [mul_assoc, ← exp_add]; simp
    have het : |(x - t) / ς| ≤ |e0| + 1 := by
      have e : (x - t) / ς = e0 + (t0 - t) / ς := by simp only [e0]; field_simp; ring
      rw [e]
      have : |(t0 - t) / ς| ≤ 1 := by
        rw [abs_div, abs_of_pos hς, div_le_one hς]; exact hd
      exact (abs_add_le _ _).trans (by linarith)
    have hq := hlo ((x - t) / ς)
    have hq' : c1 * exp (-|e0|) * exp (-1) ≤ q ((x - t) / ς) := by
      refine le_trans ?_ hq
      rw [mul_assoc, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hc1.le
    calc m = (p t0 * exp (-(1 / 4 + G0))) * (c1 * exp (-|e0|) * exp (-1)) := by
          rw [hm]; rw [show -(5 / 4 + G0) = -(1 / 4 + G0) + -1 by ring, exp_add]; ring
      _ ≤ p t * q ((x - t) / ς) := mul_le_mul hpt hq' (by positivity) (hp t).le
  have hpq0 : ∀ t, 0 ≤ p t * q ((x - t) / ς) := fun t =>
    mul_nonneg (hp t).le (q_pos hc1 hlo _).le
  have hint := pq_int hpi hqc hc1 hlo hhi (ς := ς) x
  have hZ : 2 * ς * m ≤ ZZ p q ς x := by
    have h1 : ∫ t in Icc (t0 - ς) (t0 + ς), m ≤ ∫ t in Icc (t0 - ς) (t0 + ς), p t * q ((x - t) / ς) :=
      setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc])) hint.integrableOn
        measurableSet_Icc hpt
    have h2 := setIntegral_le_integral (s := Icc (t0 - ς) (t0 + ς)) hint (Eventually.of_forall hpq0)
    rw [setIntegral_const, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at h1
    rw [ZZ]
    nlinarith
  have hq0 := hhi e0
  calc p t0 * q e0 ≤ p t0 * (c2 * exp (-|e0|)) := mul_le_mul_of_nonneg_left hq0 (hp t0).le
    _ = c2 / c1 * exp (5 / 4 + G0) * m := by
        have h : exp (5 / 4 + G0) * exp (-(5 / 4 + G0)) = 1 := by rw [← exp_add]; simp
        calc p t0 * (c2 * exp (-|e0|))
            = c2 / c1 * (exp (5 / 4 + G0) * exp (-(5 / 4 + G0))) * (p t0 * c1 * exp (-|e0|)) := by
              rw [h]; field_simp
          _ = c2 / c1 * exp (5 / 4 + G0) * m := by rw [hm]; ring
    _ ≤ c2 / c1 * exp (5 / 4 + G0) * (ZZ p q ς x / (2 * ς)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [le_div_iff₀ (by positivity)]; linarith
    _ = c2 / c1 * exp (5 / 4 + G0) / (2 * ς) * ZZ p q ς x := by ring

end est

end

end ReputationExit.FX



/-!
# Derivatives of posterior masses and integration by parts
-/

namespace ReputationExit.FX

open MeasureTheory Set Filter Topology Real Metric

noncomputable section

section deriv

variable {p q q' : ℝ → ℝ} {Q' ς c1 c2 : ℝ}

variable (hpi : Integrable p) (hp : ∀ t, 0 < p t)
  (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
  (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))

include hqd in
lemma q_cont : Continuous q := continuous_iff_continuousAt.2 fun e => (hqd e).continuousAt

include hqd in
lemma q'_meas : Measurable q' := p'_meas hqd

lemma hasDerivAt_qs (hqd : ∀ e, HasDerivAt q (q' e) e) (x t : ℝ) :
    HasDerivAt (fun x => q ((x - t) / ς)) (q' ((x - t) / ς) / ς) x := by
  have h : HasDerivAt (fun x : ℝ => (x - t) / ς) (1 / ς) x :=
    ((hasDerivAt_id x).sub_const t).div_const ς
  have := (hqd ((x - t) / ς)).comp x h
  rw [show q' ((x - t) / ς) / ς = q' ((x - t) / ς) * (1 / ς) by ring]
  exact this

include hpi hp hqd hq'b hς hc1 hlo hhi in
/-- Differentiation under the integral sign for the posterior masses. -/
lemma hasDerivAt_wint (s : Set ℝ) (x0 : ℝ) :
    HasDerivAt (fun x => ∫ t in s, p t * q ((x - t) / ς))
      (∫ t in s, p t * (q' ((x0 - t) / ς) / ς)) x0 := by
  have hqc := q_cont hqd
  have hpm : AEStronglyMeasurable p (volume.restrict s) := hpi.aestronglyMeasurable.restrict
  have hFm : ∀ x, AEStronglyMeasurable (fun t => p t * q ((x - t) / ς)) (volume.restrict s) :=
    fun x => hpm.mul (hqc.comp ((continuous_const.sub continuous_id).div_const _)).aestronglyMeasurable
  have hQ : 0 ≤ Q' := (abs_nonneg _).trans (hq'b 0)
  have hbound : ∀ x t, ‖p t * (q' ((x - t) / ς) / ς)‖ ≤ p t * (Q' / ς) := by
    intro x t
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp t), abs_div, abs_of_pos hς]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hq'b _) hς.le) (hp t).le
  have hbi : Integrable (fun t => p t * (Q' / ς)) (volume.restrict s) :=
    (hpi.mul_const _).integrableOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict s)
    (F := fun x t => p t * q ((x - t) / ς)) (F' := fun x t => p t * (q' ((x - t) / ς) / ς))
    (bound := fun t => p t * (Q' / ς)) univ_mem (Eventually.of_forall hFm) ?_ ?_
    (Eventually.of_forall fun t x _ => hbound x t) hbi
    (Eventually.of_forall fun t x _ => (hasDerivAt_qs hqd x t).const_mul (p t))).2
  · exact (pq_int hpi hqc hc1 hlo hhi x0).integrableOn
  · exact hpm.mul (((q'_meas hqd).comp
      ((measurable_const.sub measurable_id).div_const _)).div_const _).aestronglyMeasurable

end deriv

section ibp

variable {p p' g q q' : ℝ → ℝ} {Q' ς c1 c2 S P : ℝ}

variable (hpi : Integrable p) (hp : ∀ t, 0 < p t) (hpd : ∀ t, HasDerivAt p (p' t) t)
  (hpP : ∀ t, p t ≤ P) (hg : ∀ t, 0 ≤ g t) (hgi : Integrable g)
  (hb : ∀ t, |p' t| ≤ (S + g t) * p t)
  (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
  (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))

include hpi hpd hpP hg hgi hb hqd hc1 hlo hhi in
lemma p'q_int (x : ℝ) : Integrable (fun t => p' t * q ((x - t) / ς)) := by
  have hqc := q_cont hqd
  have hc2 := c2_pos hc1 hlo hhi
  refine Integrable.mono' ((hpi.const_mul (c2 * S)).add (hgi.const_mul (c2 * P))) ?_
    (Eventually.of_forall fun t => ?_)
  · exact ((p'_meas hpd).mul (hqc.measurable.comp
      ((measurable_const.sub measurable_id).div_const _))).aestronglyMeasurable
  · have hq := q_le hc1 hlo hhi ((x - t) / ς)
    have hq0 := (q_pos hc1 hlo ((x - t) / ς)).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    have h1 : |p' t| * q ((x - t) / ς) ≤ (S + g t) * p t * c2 :=
      mul_le_mul (hb t) hq hq0 ((abs_nonneg _).trans (hb t))
    have h2 : g t * p t ≤ g t * P := mul_le_mul_of_nonneg_left (hpP t) (hg t)
    show |p' t| * q ((x - t) / ς) ≤ c2 * S * p t + c2 * P * g t
    nlinarith

include hpi hp hqd hq'b hς in
lemma pq'_int (s : Set ℝ) (x : ℝ) :
    IntegrableOn (fun t => p t * (q' ((x - t) / ς) / ς)) s := by
  have hpm : AEStronglyMeasurable p volume := hpi.aestronglyMeasurable
  refine (Integrable.mono' (hpi.mul_const (Q' / ς)) ?_ (Eventually.of_forall fun t => ?_)).integrableOn
  · exact hpm.mul (((q'_meas hqd).comp
      ((measurable_const.sub measurable_id).div_const _)).div_const _).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp t), abs_div, abs_of_pos hς]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hq'b _) hς.le) (hp t).le

include hp hpP hc1 hlo hhi hς in
lemma tend_atBot (x : ℝ) : Tendsto (fun t => p t * q ((x - t) / ς)) atBot (𝓝 0) := by
  have hc2 := c2_pos hc1 hlo hhi
  have h1 : Tendsto (fun t : ℝ => (x - t) / ς) atBot atTop :=
    (tendsto_atTop_add_const_left _ x tendsto_neg_atBot_atTop |>.congr (fun t => by ring)).atTop_div_const hς
  have h2 : Tendsto (fun t : ℝ => P * (c2 * exp (-|(x - t) / ς|))) atBot (𝓝 0) := by
    have := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_abs_atTop_atTop.comp h1)).const_mul c2
    simpa using this.const_mul P
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun t => mul_nonneg (hp t).le (q_pos hc1 hlo _).le) (fun t => ?_)
  exact mul_le_mul (hpP t) (hhi _) (q_pos hc1 hlo _).le ((hp t).le.trans (hpP t))

include hp hpP hc1 hlo hhi hς in
lemma tend_atTop (x : ℝ) : Tendsto (fun t => p t * q ((x - t) / ς)) atTop (𝓝 0) := by
  have hc2 := c2_pos hc1 hlo hhi
  have h1 : Tendsto (fun t : ℝ => (t - x) / ς) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-x) tendsto_id |>.congr (fun t => by simp only [id]; ring)).atTop_div_const hς
  have h2 : Tendsto (fun t : ℝ => P * (c2 * exp (-|(x - t) / ς|))) atTop (𝓝 0) := by
    have := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_abs_atTop_atTop.comp h1)).const_mul c2
    have e : ∀ t : ℝ, |(t - x) / ς| = |(x - t) / ς| := fun t => by
      rw [← abs_neg]; congr 1; ring
    simpa [Function.comp_def, e] using this.const_mul P
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun t => mul_nonneg (hp t).le (q_pos hc1 hlo _).le) (fun t => ?_)
  exact mul_le_mul (hpP t) (hhi _) (q_pos hc1 hlo _).le ((hp t).le.trans (hpP t))

lemma hasDerivAt_qt (hqd : ∀ e, HasDerivAt q (q' e) e) (x t : ℝ) :
    HasDerivAt (fun t => q ((x - t) / ς)) (-(q' ((x - t) / ς) / ς)) t := by
  have h : HasDerivAt (fun t : ℝ => (x - t) / ς) (-1 / ς) t := by
    simpa using ((hasDerivAt_id t).const_sub x).div_const ς
  have := (hqd ((x - t) / ς)).comp t h
  rw [show -(q' ((x - t) / ς) / ς) = q' ((x - t) / ς) * (-1 / ς) by ring]
  exact this

include hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi in
/-- Integration by parts below `θ`. -/
lemma ibp_Iic (x θ : ℝ) :
    ∫ t in Iic θ, p t * (q' ((x - t) / ς) / ς) =
      -(p θ * q ((x - θ) / ς)) + ∫ t in Iic θ, p' t * q ((x - t) / ς) := by
  have hqc := q_cont hqd
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have hcont : Continuous (fun t => p t * q ((x - t) / ς)) :=
    hpc.mul (hqc.comp ((continuous_const.sub continuous_id).div_const _))
  have key := integral_Iic_mul_deriv_eq_deriv_mul (a := θ) (u := p) (u' := p')
    (v := fun t => q ((x - t) / ς)) (v' := fun t => -(q' ((x - t) / ς) / ς))
    (a' := p θ * q ((x - θ) / ς)) (b' := 0)
    (fun t _ => hpd t) (fun t _ => hasDerivAt_qt hqd x t)
    (by
      have := (pq'_int hpi hp hqd hq'b hς (Iic θ) x).neg
      refine this.congr_fun (fun t _ => ?_) measurableSet_Iic
      simp [Pi.mul_apply])
    ((p'q_int hpi hpd hpP hg hgi hb hqd hc1 hlo hhi x).integrableOn)
    ((hcont.tendsto θ).mono_left nhdsWithin_le_nhds)
    (tend_atBot hp hpP hς hc1 hlo hhi x)
  have e : ∫ t in Iic θ, p t * -(q' ((x - t) / ς) / ς) =
      -∫ t in Iic θ, p t * (q' ((x - t) / ς) / ς) := by
    rw [← integral_neg]; congr 1; funext t; ring
  rw [e] at key
  linarith

include hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi in
/-- Integration by parts above `θ`. -/
lemma ibp_Ioi (x θ : ℝ) :
    ∫ t in Ioi θ, p t * (q' ((x - t) / ς) / ς) =
      p θ * q ((x - θ) / ς) + ∫ t in Ioi θ, p' t * q ((x - t) / ς) := by
  have hqc := q_cont hqd
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have hcont : Continuous (fun t => p t * q ((x - t) / ς)) :=
    hpc.mul (hqc.comp ((continuous_const.sub continuous_id).div_const _))
  have key := integral_Ioi_mul_deriv_eq_deriv_mul (a := θ) (u := p) (u' := p')
    (v := fun t => q ((x - t) / ς)) (v' := fun t => -(q' ((x - t) / ς) / ς))
    (a' := p θ * q ((x - θ) / ς)) (b' := 0)
    (fun t _ => hpd t) (fun t _ => hasDerivAt_qt hqd x t)
    (by
      have := (pq'_int hpi hp hqd hq'b hς (Ioi θ) x).neg
      refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp [Pi.mul_apply])
    ((p'q_int hpi hpd hpP hg hgi hb hqd hc1 hlo hhi x).integrableOn)
    ((hcont.tendsto θ).mono_left nhdsWithin_le_nhds)
    (tend_atTop hp hpP hς hc1 hlo hhi x)
  have e : ∫ t in Ioi θ, p t * -(q' ((x - t) / ς) / ς) =
      -∫ t in Ioi θ, p t * (q' ((x - t) / ς) / ς) := by
    rw [← integral_neg]; congr 1; funext t; ring
  rw [e] at key
  linarith

end ibp


end

end ReputationExit.FX


/-!
# QS1: derivative of the Laplacian cutoff belief along the noise parametrization

`H(e) = N(y(e), Q(e)) / Z(y(e))` with `y(e) = Q(e) + ς e`, `Q` the noise cdf.
-/

namespace ReputationExit.QS

open MeasureTheory Set Filter Topology Real Asymptotics ReputationExit.FX

noncomputable section

/-- The noise cdf. -/
def Qc (q : ℝ → ℝ) (e : ℝ) : ℝ := ∫ u in Iic e, q u

/-- The cutoff signal whose threshold state is `Qc e`. -/
def yy (q : ℝ → ℝ) (ς e : ℝ) : ℝ := Qc q e + ς * e

lemma Qc_hasDerivAt {q : ℝ → ℝ} (hqc : Continuous q) (hqi : Integrable q) (e : ℝ) :
    HasDerivAt (Qc q) (q e) e := by
  have h : ∀ x, Qc q x = Qc q 0 + ∫ u in (0 : ℝ)..x, q u := by
    intro x
    have := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (f := q) (a := 0) (b := x)
      hqi.integrableOn hqi.integrableOn
    unfold Qc; linarith
  have h2 : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, q u) (q e) e :=
    intervalIntegral.integral_hasDerivAt_right (hqc.intervalIntegrable _ _)
      (hqc.stronglyMeasurableAtFilter _ _) hqc.continuousAt
  have h3 := h2.const_add (Qc q 0)
  exact h3.congr_of_eventuallyEq (Eventually.of_forall fun x => h x)

lemma yy_hasDerivAt {q : ℝ → ℝ} {ς : ℝ} (hqc : Continuous q) (hqi : Integrable q) (e : ℝ) :
    HasDerivAt (yy q ς) (q e + ς) e := by
  have h1 : HasDerivAt (fun x => ς * x) (ς * 1) e := (hasDerivAt_id e).const_mul ς
  have := (Qc_hasDerivAt hqc hqi e).add h1
  rw [mul_one] at this
  exact this

lemma yy_sub {q : ℝ → ℝ} {ς : ℝ} (hς : 0 < ς) (e : ℝ) : (yy q ς e - Qc q e) / ς = e := by
  unfold yy; field_simp; ring

section comp

variable {p q q' : ℝ → ℝ} {Q' ς c1 c2 P : ℝ}

variable (hpi : Integrable p) (hp : ∀ t, 0 < p t) (hpc : Continuous p) (hpP : ∀ t, p t ≤ P)
  (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
  (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))

include hqd hq'b in
lemma q_lip (a b : ℝ) : |q a - q b| ≤ Q' * |a - b| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := q) (f' := q') (s := univ)
    (fun x _ => (hqd x).hasDerivWithinAt) (fun x _ => by rw [Real.norm_eq_abs]; exact hq'b x)
    convex_univ (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using this

/-- A remainder bounded by a product of two small increments is `o(e - e0)`. -/
lemma hasDerivAt_zero_of_bound {D X T : ℝ → ℝ} {e0 X' T' K : ℝ} (hX : HasDerivAt X X' e0)
    (hT : HasDerivAt T T' e0) (h0 : D e0 = 0)
    (hD : ∀ e, |D e| ≤ K * (|T e - T e0| * |X e - X e0|)) : HasDerivAt D 0 e0 := by
  rw [hasDerivAt_iff_isLittleO]
  simp only [h0, sub_zero, smul_eq_mul, mul_zero]
  have hXo : (fun e => X e - X e0) =O[𝓝 e0] (fun e => e - e0) := hX.isBigO_sub
  have hTo : (fun e => T e - T e0) =o[𝓝 e0] (fun _ => (1 : ℝ)) := by
    rw [isLittleO_one_iff]
    have := (hT.continuousAt.tendsto).sub_const (T e0)
    simpa using this
  have hprod := hTo.mul_isBigO hXo
  simp only [one_mul] at hprod
  refine IsBigO.trans_isLittleO ?_ hprod
  refine IsBigO.of_bound K (Eventually.of_forall fun e => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact hD e

include hpi hp hpc hpP hqd hq'b hς hc1 hlo hhi in
/-- Chain rule for the unnormalized mass below a moving threshold at a moving signal. -/
lemma hasDerivAt_NN_comp {X T : ℝ → ℝ} {e0 X' T' : ℝ} (hX : HasDerivAt X X' e0)
    (hT : HasDerivAt T T' e0) :
    HasDerivAt (fun e => NN p q ς (X e) (T e))
      ((∫ t in Iic (T e0), p t * (q' ((X e0 - t) / ς) / ς)) * X' +
        p (T e0) * q ((X e0 - T e0) / ς) * T') e0 := by
  have hqc := q_cont hqd
  set f : ℝ → ℝ → ℝ := fun x t => p t * q ((x - t) / ς) with hf
  have hfc : ∀ x, Continuous (f x) := fun x =>
    hpc.mul (hqc.comp ((continuous_const.sub continuous_id).div_const _))
  have hfi : ∀ x, Integrable (f x) := fun x => pq_int hpi hqc hc1 hlo hhi x
  -- split
  have hsplit : ∀ e, NN p q ς (X e) (T e) = NN p q ς (X e) (T e0) +
      ((∫ t in (T e0)..(T e), f (X e0) t) + ∫ t in (T e0)..(T e), (f (X e) t - f (X e0) t)) := by
    intro e
    have h1 := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (f := f (X e)) (a := T e0)
      (b := T e) (hfi _).integrableOn (hfi _).integrableOn
    have h2 : ∫ t in (T e0)..(T e), (f (X e) t - f (X e0) t) =
        (∫ t in (T e0)..(T e), f (X e) t) - ∫ t in (T e0)..(T e), f (X e0) t :=
      intervalIntegral.integral_sub ((hfc _).intervalIntegrable _ _) ((hfc _).intervalIntegrable _ _)
    unfold NN
    rw [h2]
    simp only [hf] at h1 ⊢
    linarith
  -- part 1
  have hA : HasDerivAt (fun e => NN p q ς (X e) (T e0))
      ((∫ t in Iic (T e0), p t * (q' ((X e0 - t) / ς) / ς)) * X') e0 :=
    (hasDerivAt_wint hpi hp hqd hq'b hς hc1 hlo hhi (Iic (T e0)) (X e0)).comp e0 hX
  -- part 2: FTC
  have hB0 : HasDerivAt (fun u => ∫ t in (T e0)..u, f (X e0) t) (f (X e0) (T e0)) (T e0) :=
    intervalIntegral.integral_hasDerivAt_right ((hfc _).intervalIntegrable _ _)
      ((hfc _).stronglyMeasurableAtFilter _ _) (hfc _).continuousAt
  have hB : HasDerivAt (fun e => ∫ t in (T e0)..(T e), f (X e0) t) (f (X e0) (T e0) * T') e0 :=
    hB0.comp e0 hT
  -- part 3: remainder
  have hQ : 0 ≤ Q' := (abs_nonneg _).trans (hq'b 0)
  have hP : 0 ≤ P := (hp 0).le.trans (hpP 0)
  have hC : HasDerivAt (fun e => ∫ t in (T e0)..(T e), (f (X e) t - f (X e0) t)) 0 e0 := by
    refine hasDerivAt_zero_of_bound (K := P * (Q' / ς)) hX hT (by simp) (fun e => ?_)
    have hb : ∀ t, ‖f (X e) t - f (X e0) t‖ ≤ P * (Q' / ς) * |X e - X e0| := by
      intro t
      simp only [hf, Real.norm_eq_abs]
      rw [← mul_sub, abs_mul, abs_of_pos (hp t)]
      have hl := q_lip hqd hq'b ((X e - t) / ς) ((X e0 - t) / ς)
      have h3 : |(X e - t) / ς - (X e0 - t) / ς| = |X e - X e0| / ς := by
        rw [← sub_div, abs_div, abs_of_pos hς]; ring_nf
      rw [h3] at hl
      calc p t * |q ((X e - t) / ς) - q ((X e0 - t) / ς)| ≤ P * (Q' * (|X e - X e0| / ς)) :=
            mul_le_mul (hpP t) hl (abs_nonneg _) hP
        _ = P * (Q' / ς) * |X e - X e0| := by ring
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := T e0) (b := T e)
      (fun t _ => hb t)
    rw [Real.norm_eq_abs] at this
    calc _ ≤ P * (Q' / ς) * |X e - X e0| * |T e - T e0| := this
      _ = P * (Q' / ς) * (|T e - T e0| * |X e - X e0|) := by ring
  have hsum := hA.add (hB.add hC)
  simp only [add_zero] at hsum
  have := hsum.congr_of_eventuallyEq (Eventually.of_forall fun e => hsplit e)
  simpa [hf] using this

end comp

section main

variable {p p' g q q' : ℝ → ℝ} {Q' ς c1 c2 S P : ℝ}

variable (hpi : Integrable p) (hp : ∀ t, 0 < p t) (hpd : ∀ t, HasDerivAt p (p' t) t)
  (hpP : ∀ t, p t ≤ P) (hg : ∀ t, 0 ≤ g t) (hgi : Integrable g)
  (hb : ∀ t, |p' t| ≤ (S + g t) * p t)
  (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
  (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))
  (hqi : Integrable q)

/-- `A`: the prior-slope integral below the threshold. -/
def AA (p' q : ℝ → ℝ) (ς x θ : ℝ) : ℝ := ∫ t in Iic θ, p' t * q ((x - t) / ς)
/-- `B`: the prior-slope integral above the threshold. -/
def BB (p' q : ℝ → ℝ) (ς x θ : ℝ) : ℝ := ∫ t in Ioi θ, p' t * q ((x - t) / ς)

include hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi hqi in
/-- Derivative of the unnormalized mass below the cutoff threshold along `e`. -/
lemma hasDerivAt_Nt (e0 : ℝ) :
    HasDerivAt (fun e => NN p q ς (yy q ς e) (Qc q e))
      (-(ς * p (Qc q e0) * q e0) + (q e0 + ς) * AA p' q ς (yy q ς e0) (Qc q e0)) e0 := by
  have hqc := q_cont hqd
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have h := hasDerivAt_NN_comp hpi hp hpc hpP hqd hq'b hς hc1 hlo hhi
    (yy_hasDerivAt (ς := ς) hqc hqi e0) (Qc_hasDerivAt hqc hqi e0)
  rw [ibp_Iic hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi, yy_sub hς] at h
  refine h.congr_deriv ?_
  unfold AA; ring

include hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi hqi in
/-- Derivative of the total unnormalized mass along `e`. -/
lemma hasDerivAt_Zt (e0 : ℝ) :
    HasDerivAt (fun e => ZZ p q ς (yy q ς e))
      ((q e0 + ς) * (AA p' q ς (yy q ς e0) (Qc q e0) + BB p' q ς (yy q ς e0) (Qc q e0))) e0 := by
  have hqc := q_cont hqd
  have h := (hasDerivAt_wint hpi hp hqd hq'b hς hc1 hlo hhi univ (yy q ς e0)).comp e0
    (yy_hasDerivAt (ς := ς) hqc hqi e0)
  simp only [Measure.restrict_univ] at h
  set x0 := yy q ς e0
  set θ0 := Qc q e0
  have hint : Integrable (fun t => p t * (q' ((x0 - t) / ς) / ς)) := by
    have := pq'_int hpi hp hqd hq'b hς univ x0
    simpa using this
  have hsplit : ∫ t, p t * (q' ((x0 - t) / ς) / ς) =
      (∫ t in Iic θ0, p t * (q' ((x0 - t) / ς) / ς)) +
        ∫ t in Ioi θ0, p t * (q' ((x0 - t) / ς) / ς) :=
    (intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn).symm
  rw [hsplit, ibp_Iic hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi,
    ibp_Ioi hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi] at h
  refine h.congr_deriv ?_
  unfold AA BB; ring

include hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi hqi in
/-- **Derivative of the Laplacian cutoff belief.** With `N = NN`, `Z = ZZ`, `A = AA`, `B = BB`
evaluated at the signal `y(e)` and threshold `Q(e)`:
`d/de (N/Z) = (-ς p(Q(e)) q(e) Z + (q(e)+ς)(A Z - N (A+B))) / Z²`. -/
theorem hasDerivAt_belief (e0 : ℝ) :
    HasDerivAt (fun e => NN p q ς (yy q ς e) (Qc q e) / ZZ p q ς (yy q ς e))
      ((-(ς * p (Qc q e0) * q e0) * ZZ p q ς (yy q ς e0) +
        (q e0 + ς) * (AA p' q ς (yy q ς e0) (Qc q e0) * ZZ p q ς (yy q ς e0) -
          NN p q ς (yy q ς e0) (Qc q e0) *
            (AA p' q ς (yy q ς e0) (Qc q e0) + BB p' q ς (yy q ς e0) (Qc q e0)))) /
        ZZ p q ς (yy q ς e0) ^ 2) e0 := by
  have hqc := q_cont hqd
  have hZ : ZZ p q ς (yy q ς e0) ≠ 0 := by
    unfold ZZ
    refine (integral_pos_iff_support_of_nonneg (fun t => (mul_pos (hp t) (q_pos hc1 hlo _)).le)
      (pq_int hpi hqc hc1 hlo hhi _)).2 ?_ |>.ne'
    have : Function.support (fun t => p t * q ((yy q ς e0 - t) / ς)) = univ := by
      ext t
      simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
      exact (mul_pos (hp t) (q_pos hc1 hlo _)).ne'
    rw [this]; simp
  have h := (hasDerivAt_Nt hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi hqi e0).div
    (hasDerivAt_Zt hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi hqi e0) hZ
  refine h.congr_deriv ?_
  ring

end main

end

end ReputationExit.QS


/-!
# QS2: the covariance term of the Laplacian-belief derivative is small for priors whose score is
Lipschitz up to a part of small total mass.
-/

namespace ReputationExit.QS

open MeasureTheory Set Filter Topology Real ReputationExit.FX

noncomputable section

lemma two_sided_exp {b : ℝ} (hb : 0 < b) (θ K : ℝ) :
    Integrable (fun t => K * exp (-(b * |t - θ|))) ∧
      ∫ t, K * exp (-(b * |t - θ|)) = 2 * K / b := by
  have hIic : EqOn (fun t => K * exp (-(b * |t - θ|))) (fun t => K * exp (b * (t - θ))) (Iic θ) := by
    intro t ht
    simp only [mem_Iic] at ht
    simp only
    rw [abs_of_nonpos (by linarith)]; ring_nf
  have hIoi : EqOn (fun t => K * exp (-(b * |t - θ|))) (fun t => K * exp (-(b * (t - θ)))) (Ioi θ) := by
    intro t ht
    simp only [mem_Ioi] at ht
    simp only
    rw [abs_of_pos (by linarith)]
  have i1 : IntegrableOn (fun t => K * exp (-(b * |t - θ|))) (Iic θ) :=
    (exp_tail_Iic_int hb θ K).congr_fun hIic.symm measurableSet_Iic
  have i2 : IntegrableOn (fun t => K * exp (-(b * |t - θ|))) (Ioi θ) :=
    (exp_tail_Ioi_int hb θ K).congr_fun hIoi.symm measurableSet_Ioi
  have hint : Integrable (fun t => K * exp (-(b * |t - θ|))) := by
    have := i1.union i2
    rw [Iic_union_Ioi, integrableOn_univ] at this
    exact this
  refine ⟨hint, ?_⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi i1 i2, setIntegral_congr_fun measurableSet_Iic hIic,
    setIntegral_congr_fun measurableSet_Ioi hIoi, exp_tail_Iic hb, exp_tail_Ioi hb]
  ring

section bounds

variable {p q : ℝ → ℝ} {S Ω c2 ς : ℝ}

lemma w_le (hp : ∀ t, 0 < p t) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))
    (hrat : ∀ t θ, p t ≤ p θ * exp (S * |t - θ| + Ω)) (hς : 0 < ς) (hc2 : 0 ≤ c2)
    (hqn : ∀ e, 0 ≤ q e) (x θ t : ℝ) :
    p t * q ((x - t) / ς) ≤
      p θ * c2 * exp (Ω + |x - θ| / ς) * exp (-((1 / ς - S) * |t - θ|)) := by
  have h1 : q ((x - t) / ς) ≤ c2 * exp (-(|x - t| / ς)) := by
    have := hhi ((x - t) / ς)
    rwa [abs_div, abs_of_pos hς] at this
  have hq0 : 0 ≤ c2 * exp (-(|x - t| / ς)) := by positivity
  have h2 : |t - θ| ≤ |x - t| + |x - θ| := by
    calc |t - θ| = |(x - θ) - (x - t)| := by ring_nf
      _ ≤ |x - θ| + |x - t| := abs_sub _ _
      _ = |x - t| + |x - θ| := by ring
  calc p t * q ((x - t) / ς) ≤ (p θ * exp (S * |t - θ| + Ω)) * (c2 * exp (-(|x - t| / ς))) :=
        mul_le_mul (hrat t θ) h1 (hqn _) (mul_nonneg (hp θ).le (exp_pos _).le)
    _ = p θ * c2 * exp (S * |t - θ| + Ω - |x - t| / ς) := by
        rw [sub_eq_add_neg (S * |t - θ| + Ω), exp_add (S * |t - θ| + Ω)]; ring
    _ ≤ p θ * c2 * exp (Ω + |x - θ| / ς - (1 / ς - S) * |t - θ|) := by
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (mul_nonneg (hp θ).le hc2)
        have : |t - θ| / ς ≤ |x - t| / ς + |x - θ| / ς := by
          rw [← add_div]; exact div_le_div_of_nonneg_right h2 hς.le
        have e1 : (1 / ς - S) * |t - θ| = |t - θ| / ς - S * |t - θ| := by ring
        rw [e1]; linarith
    _ = p θ * c2 * exp (Ω + |x - θ| / ς) * exp (-((1 / ς - S) * |t - θ|)) := by
        rw [mul_assoc (p θ * c2), ← exp_add]; ring_nf

lemma abs_exp_le {a : ℝ} (ha : 0 < a) (r : ℝ) :
    |r| * exp (-(a * |r|)) ≤ 2 / a * exp (-(a / 2 * |r|)) := by
  have h1 : a / 2 * |r| ≤ exp (a / 2 * |r|) := by
    have := add_one_le_exp (a / 2 * |r|); linarith
  have h2 : |r| ≤ 2 / a * exp (a / 2 * |r|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith
  calc |r| * exp (-(a * |r|)) ≤ 2 / a * exp (a / 2 * |r|) * exp (-(a * |r|)) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = 2 / a * exp (-(a / 2 * |r|)) := by
        rw [mul_assoc, ← exp_add]; ring_nf

lemma int_absw {w : ℝ → ℝ} {K0 a θ : ℝ} (ha : 0 < a) (hK : 0 ≤ K0) (hwm : Continuous w)
    (hw0 : ∀ t, 0 ≤ w t) (hw : ∀ t, w t ≤ K0 * exp (-(a * |t - θ|))) :
    Integrable (fun t => |t - θ| * w t) ∧ ∫ t, |t - θ| * w t ≤ 8 * K0 / a ^ 2 := by
  have hb : ∀ t, |t - θ| * w t ≤ (2 * K0 / a) * exp (-(a / 2 * |t - θ|)) := by
    intro t
    calc |t - θ| * w t ≤ |t - θ| * (K0 * exp (-(a * |t - θ|))) :=
          mul_le_mul_of_nonneg_left (hw t) (abs_nonneg _)
      _ = K0 * (|t - θ| * exp (-(a * |t - θ|))) := by ring
      _ ≤ K0 * (2 / a * exp (-(a / 2 * |t - θ|))) :=
          mul_le_mul_of_nonneg_left (abs_exp_le ha _) hK
      _ = (2 * K0 / a) * exp (-(a / 2 * |t - θ|)) := by ring
  obtain ⟨hi, hv⟩ := two_sided_exp (b := a / 2) (by linarith) θ (2 * K0 / a)
  have hm : AEStronglyMeasurable (fun t => |t - θ| * w t) volume :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).mul hwm).aestronglyMeasurable
  have hint : Integrable (fun t => |t - θ| * w t) :=
    Integrable.mono' hi hm (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hw0 t))]; exact hb t)
  refine ⟨hint, ?_⟩
  calc ∫ t, |t - θ| * w t ≤ ∫ t, (2 * K0 / a) * exp (-(a / 2 * |t - θ|)) :=
        integral_mono hint hi hb
    _ = 8 * K0 / a ^ 2 := by rw [hv]; field_simp; ring

lemma int_s2w {w s2 : ℝ → ℝ} {K0 Ω : ℝ} (hwm : Continuous w) (hw0 : ∀ t, 0 ≤ w t)
    (hw : ∀ t, w t ≤ K0) (hs2 : Integrable s2) (hΩ : ∫ t, |s2 t| ≤ Ω) :
    Integrable (fun t => |s2 t| * w t) ∧ ∫ t, |s2 t| * w t ≤ K0 * Ω := by
  have hK : 0 ≤ K0 := (hw0 0).trans (hw 0)
  have hint : Integrable (fun t => |s2 t| * w t) :=
    hs2.abs.mul_bdd hwm.aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw0 t)]; exact hw t)
  refine ⟨hint, ?_⟩
  calc ∫ t, |s2 t| * w t ≤ ∫ t, K0 * |s2 t| :=
        integral_mono hint (hs2.abs.const_mul K0) (fun t => by
          rw [mul_comm K0]; exact mul_le_mul_of_nonneg_left (hw t) (abs_nonneg _))
    _ = K0 * ∫ t, |s2 t| := integral_const_mul _ _
    _ ≤ K0 * Ω := mul_le_mul_of_nonneg_left hΩ hK

/-- The covariance identity and bound, for a generic positive weight `w`. -/
lemma cov_generic {w s1 s2 : ℝ → ℝ} {θ L2 : ℝ} (hwc : Continuous w) (hw0 : ∀ t, 0 ≤ w t)
    (hwi : Integrable w) (hs1 : ∀ t t', |s1 t - s1 t'| ≤ L2 * |t - t'|)
    (hs2w : Integrable (fun t => s2 t * w t)) (hdw : Integrable (fun t => |t - θ| * w t)) :
    |(∫ t in Iic θ, (s1 t + s2 t) * w t) * (∫ t, w t) -
        (∫ t in Iic θ, w t) * ((∫ t in Iic θ, (s1 t + s2 t) * w t) +
          ∫ t in Ioi θ, (s1 t + s2 t) * w t)| ≤
      (∫ t, w t) * (L2 * (∫ t, |t - θ| * w t) + ∫ t, |s2 t| * w t) := by
  have hL2 : 0 ≤ L2 := by
    have := hs1 1 0; norm_num at this; linarith [abs_nonneg (s1 1 - s1 0)]
  have hs1c : Continuous s1 := by
    refine Metric.continuous_iff.2 fun t ε hε => ⟨ε / (L2 + 1), by positivity, fun t' ht' => ?_⟩
    rw [Real.dist_eq] at ht' ⊢
    calc |s1 t' - s1 t| ≤ L2 * |t' - t| := hs1 t' t
      _ ≤ (L2 + 1) * |t' - t| := by nlinarith [abs_nonneg (t' - t)]
      _ < (L2 + 1) * (ε / (L2 + 1)) := by gcongr
      _ = ε := by field_simp
  -- integrable pieces
  have hd1 : Integrable (fun t => (s1 t - s1 θ) * w t) := by
    refine Integrable.mono' (hdw.const_mul L2) ((hs1c.sub continuous_const).mul hwc).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 t), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hs1 t θ) (hw0 t)
  have hs2a : Integrable (fun t => |s2 t| * w t) := by
    have := hs2w.abs
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [abs_mul, abs_of_nonneg (hw0 t)]
  have hsplit : ∀ s : Set ℝ, ∫ t in s, (s1 t + s2 t) * w t =
      s1 θ * (∫ t in s, w t) + (∫ t in s, (s1 t - s1 θ) * w t) + ∫ t in s, s2 t * w t := by
    intro s
    have h : ∀ t, (s1 t + s2 t) * w t = (s1 θ * w t + (s1 t - s1 θ) * w t) + s2 t * w t :=
      fun t => by ring
    simp_rw [h]
    have i1 : IntegrableOn (fun t => s1 θ * w t) s := (hwi.const_mul _).integrableOn
    have i2 : IntegrableOn (fun t => (s1 t - s1 θ) * w t) s := hd1.integrableOn
    have i3 : IntegrableOn (fun t => s2 t * w t) s := hs2w.integrableOn
    have i12 : IntegrableOn (fun t => s1 θ * w t + (s1 t - s1 θ) * w t) s := i1.add i2
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul]
  set N := ∫ t in Iic θ, w t
  set U := ∫ t in Ioi θ, w t
  have hZ : ∫ t, w t = N + U := (intervalIntegral.integral_Iic_add_Ioi hwi.integrableOn hwi.integrableOn).symm
  have hN0 : 0 ≤ N := setIntegral_nonneg measurableSet_Iic fun t _ => hw0 t
  have hU0 : 0 ≤ U := setIntegral_nonneg measurableSet_Ioi fun t _ => hw0 t
  set A1 := ∫ t in Iic θ, (s1 t - s1 θ) * w t
  set B1 := ∫ t in Ioi θ, (s1 t - s1 θ) * w t
  set A2 := ∫ t in Iic θ, s2 t * w t
  set B2 := ∫ t in Ioi θ, s2 t * w t
  rw [hsplit, hsplit, hZ]
  have hkey : (s1 θ * N + A1 + A2) * (N + U) - N * (s1 θ * N + A1 + A2 + (s1 θ * U + B1 + B2)) =
      (A1 + A2) * U - N * (B1 + B2) := by ring
  rw [hkey]
  -- bounds on the pieces
  have bnd1 : ∀ s : Set ℝ, MeasurableSet s →
      |∫ t in s, (s1 t - s1 θ) * w t| ≤ L2 * ∫ t in s, |t - θ| * w t := by
    intro s hs
    calc |∫ t in s, (s1 t - s1 θ) * w t| ≤ ∫ t in s, |(s1 t - s1 θ) * w t| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in s, L2 * (|t - θ| * w t) := by
          refine setIntegral_mono_on hd1.abs.integrableOn (hdw.const_mul L2).integrableOn hs
            (fun t _ => ?_)
          rw [abs_mul, abs_of_nonneg (hw0 t), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hs1 t θ) (hw0 t)
      _ = L2 * ∫ t in s, |t - θ| * w t := integral_const_mul _ _
  have bnd2 : ∀ s : Set ℝ, |∫ t in s, s2 t * w t| ≤ ∫ t in s, |s2 t| * w t := by
    intro s
    calc |∫ t in s, s2 t * w t| ≤ ∫ t in s, |s2 t * w t| := abs_integral_le_integral_abs
      _ = ∫ t in s, |s2 t| * w t := by
          congr 1; funext t; rw [abs_mul, abs_of_nonneg (hw0 t)]
  have hD := intervalIntegral.integral_Iic_add_Ioi (b := θ) hdw.integrableOn hdw.integrableOn
  have hS2 := intervalIntegral.integral_Iic_add_Ioi (b := θ) hs2a.integrableOn hs2a.integrableOn
  have hA1 := bnd1 (Iic θ) measurableSet_Iic
  have hB1 := bnd1 (Ioi θ) measurableSet_Ioi
  have hA2 := bnd2 (Iic θ)
  have hB2 := bnd2 (Ioi θ)
  have hpos1 : 0 ≤ ∫ t in Iic θ, |t - θ| * w t :=
    setIntegral_nonneg measurableSet_Iic fun t _ => mul_nonneg (abs_nonneg _) (hw0 t)
  have hpos2 : 0 ≤ ∫ t in Ioi θ, |t - θ| * w t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (abs_nonneg _) (hw0 t)
  have hpos3 : 0 ≤ ∫ t in Iic θ, |s2 t| * w t :=
    setIntegral_nonneg measurableSet_Iic fun t _ => mul_nonneg (abs_nonneg _) (hw0 t)
  have hpos4 : 0 ≤ ∫ t in Ioi θ, |s2 t| * w t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (abs_nonneg _) (hw0 t)
  have e1 : |(A1 + A2) * U - N * (B1 + B2)| ≤ (|A1| + |A2|) * U + N * (|B1| + |B2|) := by
    calc |(A1 + A2) * U - N * (B1 + B2)| ≤ |(A1 + A2) * U| + |N * (B1 + B2)| := abs_sub _ _
      _ = |A1 + A2| * U + N * |B1 + B2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hU0, abs_of_nonneg hN0]
      _ ≤ (|A1| + |A2|) * U + N * (|B1| + |B2|) := by
          gcongr <;> exact abs_add_le _ _
  have e2 : (|A1| + |A2|) * U + N * (|B1| + |B2|) ≤ (N + U) * (|A1| + |A2| + |B1| + |B2|) := by
    nlinarith [abs_nonneg A1, abs_nonneg A2, abs_nonneg B1, abs_nonneg B2]
  refine e1.trans (e2.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  calc |A1| + |A2| + |B1| + |B2| ≤
      L2 * ((∫ t in Iic θ, |t - θ| * w t) + ∫ t in Ioi θ, |t - θ| * w t) +
        ((∫ t in Iic θ, |s2 t| * w t) + ∫ t in Ioi θ, |s2 t| * w t) := by nlinarith
    _ = L2 * (∫ t, |t - θ| * w t) + ∫ t, |s2 t| * w t := by rw [hD, hS2]

end bounds

section neg

variable {p p' s1 s2 q q' : ℝ → ℝ} {Q' ς c1 c2 S P L2 Ω : ℝ}

variable (hpi : Integrable p) (hp : ∀ t, 0 < p t) (hpd : ∀ t, HasDerivAt p (p' t) t)
  (hpP : ∀ t, p t ≤ P) (hp' : ∀ t, p' t = p t * (s1 t + s2 t))
  (hs1 : ∀ t t', |s1 t - s1 t'| ≤ L2 * |t - t'|) (hs1b : ∀ t, |s1 t| ≤ S)
  (hs2i : Integrable s2) (hΩ : ∫ t, |s2 t| ≤ Ω)
  (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
  (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))
  (hqi : Integrable q) (hSς : S * ς ≤ 1 / 4)

set_option maxHeartbeats 1000000 in
include hpi hp hpd hpP hp' hs1 hs1b hs2i hΩ hqd hq'b hς hc1 hlo hhi hqi hSς in
/-- **Strict decrease of the Laplacian belief** at a cutoff quantile `e0` where the prior score
is Lipschitz up to a part of small mass. -/
theorem belief_deriv_neg (e0 : ℝ)
    (hcond : (c2 + ς) * c2 * exp (Ω + 2 * |e0|) * (15 * L2 * ς + Ω / ς) < c1) :
    (-(ς * p (Qc q e0) * q e0) * ZZ p q ς (yy q ς e0) +
        (q e0 + ς) * (AA p' q ς (yy q ς e0) (Qc q e0) * ZZ p q ς (yy q ς e0) -
          NN p q ς (yy q ς e0) (Qc q e0) *
            (AA p' q ς (yy q ς e0) (Qc q e0) + BB p' q ς (yy q ς e0) (Qc q e0)))) /
        ZZ p q ς (yy q ς e0) ^ 2 < 0 := by
  have hqc := q_cont hqd
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have hc2 : 0 < c2 := c2_pos hc1 hlo hhi
  have hqn : ∀ e, 0 ≤ q e := fun e => (q_pos hc1 hlo e).le
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hs1b 0)
  have hL2 : 0 ≤ L2 := by
    have := hs1 1 0; norm_num at this; linarith [abs_nonneg (s1 1 - s1 0)]
  have hΩ0 : 0 ≤ Ω := (integral_nonneg fun t => abs_nonneg (s2 t)).trans hΩ
  -- ratio bound
  have hg0 : ∀ t, 0 ≤ |s2 t| := fun t => abs_nonneg _
  have hb : ∀ t, |p' t| ≤ (S + |s2 t|) * p t := by
    intro t
    rw [hp', abs_mul, abs_of_pos (hp t), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hs1b t])) (hp t).le
  have hrat : ∀ t θ, p t ≤ p θ * exp (S * |t - θ| + Ω) :=
    ratio_le hpd hp hg0 hs2i.abs hΩ hb
  have hxθ : |yy q ς e0 - Qc q e0| / ς = |e0| := by
    rw [← abs_of_pos hς, ← abs_div, abs_of_pos hς, yy_sub hς e0]
  set x := yy q ς e0
  set θ := Qc q e0
  set w : ℝ → ℝ := fun t => p t * q ((x - t) / ς) with hw
  have hwc : Continuous w := hpc.mul (hqc.comp ((continuous_const.sub continuous_id).div_const _))
  have hw0 : ∀ t, 0 ≤ w t := fun t => mul_nonneg (hp t).le (hqn _)
  have hwi : Integrable w := pq_int hpi hqc hc1 hlo hhi x
  set K0 := p θ * c2 * exp (Ω + |x - θ| / ς) with hK0
  have hK0pos : 0 < K0 := mul_pos (mul_pos (hp θ) hc2) (exp_pos _)
  set a := 1 / ς - S with ha
  have ha_ge : 3 / (4 * ς) ≤ a := by
    rw [ha]
    have : S ≤ 1 / (4 * ς) := by rw [le_div_iff₀ (by positivity)]; linarith
    have e : 1 / ς - 1 / (4 * ς) = 3 / (4 * ς) := by field_simp; ring
    linarith
  have hapos : 0 < a := lt_of_lt_of_le (by positivity) ha_ge
  have hwle : ∀ t, w t ≤ K0 * exp (-(a * |t - θ|)) := fun t =>
    w_le hp hhi hrat hς hc2.le hqn x θ t
  have hwK : ∀ t, w t ≤ K0 := fun t =>
    (hwle t).trans (mul_le_of_le_one_right hK0pos.le (exp_le_one_iff.2 (by
      have := mul_nonneg hapos.le (abs_nonneg (t - θ)); linarith)))
  obtain ⟨hdw, hD1⟩ := int_absw hapos hK0pos.le hwc hw0 hwle
  obtain ⟨hs2a, hD2⟩ := int_s2w hwc hw0 hwK hs2i hΩ
  have hs2w : Integrable (fun t => s2 t * w t) :=
    hs2i.mul_bdd hwc.aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw0 t)]; exact hwK t)
  have hcov := cov_generic hwc hw0 hwi hs1 hs2w hdw
  -- identify the pieces
  have hAA : AA p' q ς x θ = ∫ t in Iic θ, (s1 t + s2 t) * w t := by
    unfold AA; congr 1; funext t; rw [hp']; simp only [hw]; ring
  have hBB : BB p' q ς x θ = ∫ t in Ioi θ, (s1 t + s2 t) * w t := by
    unfold BB; congr 1; funext t; rw [hp']; simp only [hw]; ring
  have hNN : NN p q ς x θ = ∫ t in Iic θ, w t := rfl
  have hZZ : ZZ p q ς x = ∫ t, w t := rfl
  rw [hNN, hZZ]
  rw [← hAA, ← hBB] at hcov
  set Z := ∫ t, w t
  set X := AA p' q ς x θ * Z - (∫ t in Iic θ, w t) * (AA p' q ς x θ + BB p' q ς x θ)
  have hZpos : 0 < Z := by
    refine (integral_pos_iff_support_of_nonneg hw0 hwi).2 ?_
    have : Function.support w = univ := by
      ext t
      simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
      exact (mul_pos (hp t) (q_pos hc1 hlo _)).ne'
    rw [this]; simp
  -- bound on X
  have h8 : 8 * K0 / a ^ 2 ≤ K0 * (15 * ς ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    have : (3 / (4 * ς)) ^ 2 ≤ a ^ 2 := by gcongr
    have e : (3 / (4 * ς)) ^ 2 * ς ^ 2 = 9 / 16 := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ K0 * 15 * ς ^ 2)]
  have hXb : |X| ≤ Z * (K0 * (15 * L2 * ς ^ 2 + Ω)) := by
    refine hcov.trans (mul_le_mul_of_nonneg_left ?_ hZpos.le)
    have := mul_le_mul_of_nonneg_left (hD1.trans h8) hL2
    nlinarith
  -- conclude
  rw [div_neg_iff]; right
  refine ⟨?_, by positivity⟩
  have hqe : c1 * exp (-|e0|) ≤ q e0 := hlo e0
  have hqe2 : q e0 ≤ c2 := q_le hc1 hlo hhi e0
  have hX : (q e0 + ς) * X ≤ (c2 + ς) * (Z * (K0 * (15 * L2 * ς ^ 2 + Ω))) := by
    calc (q e0 + ς) * X ≤ (q e0 + ς) * |X| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith [hqn e0])
      _ ≤ (c2 + ς) * (Z * (K0 * (15 * L2 * ς ^ 2 + Ω))) := by
          apply mul_le_mul (by linarith) hXb (abs_nonneg _) (by linarith)
  -- key numeric inequality
  have hK0e : K0 = p θ * c2 * exp (Ω + |e0|) := by rw [hK0, hxθ]
  have hkey : (c2 + ς) * (K0 * (15 * L2 * ς ^ 2 + Ω)) < ς * p θ * (c1 * exp (-|e0|)) := by
    rw [hK0e]
    have hpθ := hp θ
    have h1 := mul_lt_mul_of_pos_right hcond (by positivity : 0 < ς * p θ * exp (-|e0|))
    have e1 : exp (Ω + 2 * |e0|) * exp (-|e0|) = exp (Ω + |e0|) := by
      rw [← exp_add]; ring_nf
    have e2 : (c2 + ς) * c2 * exp (Ω + 2 * |e0|) * (15 * L2 * ς + Ω / ς) *
        (ς * p θ * exp (-|e0|)) =
        (c2 + ς) * (p θ * c2 * (exp (Ω + 2 * |e0|) * exp (-|e0|)) * (15 * L2 * ς ^ 2 + Ω)) := by
      field_simp
    rw [e2, e1] at h1
    linarith
  have hpq : ς * p θ * (c1 * exp (-|e0|)) * Z ≤ ς * p θ * q e0 * Z := by
    apply mul_le_mul_of_nonneg_right _ hZpos.le
    exact mul_le_mul_of_nonneg_left hqe (mul_nonneg hς.le (hp θ).le)
  have h3 := mul_lt_mul_of_pos_right hkey hZpos
  have e3 : (c2 + ς) * (K0 * (15 * L2 * ς ^ 2 + Ω)) * Z =
      (c2 + ς) * (Z * (K0 * (15 * L2 * ς ^ 2 + Ω))) := by ring
  rw [e3] at h3
  have e4 : -(ς * p θ * q e0) * Z = -(ς * p θ * q e0 * Z) := by ring
  rw [e4]
  linarith

include hpi hp hpd hpP hp' hs1 hs1b hs2i hΩ hqd hq'b hς hc1 hlo hhi hqi hSς in
/-- The Laplacian belief is strictly decreasing on `[-E0, E0]`. -/
theorem belief_strictAnti (E0 : ℝ)
    (hcond : (c2 + ς) * c2 * exp (Ω + 2 * E0) * (15 * L2 * ς + Ω / ς) < c1) :
    StrictAntiOn (fun e => NN p q ς (yy q ς e) (Qc q e) / ZZ p q ς (yy q ς e)) (Icc (-E0) E0) := by
  have hg0 : ∀ t, 0 ≤ |s2 t| := fun t => abs_nonneg _
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hs1b 0)
  have hb : ∀ t, |p' t| ≤ (S + |s2 t|) * p t := by
    intro t
    rw [hp', abs_mul, abs_of_pos (hp t), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hs1b t])) (hp t).le
  have hd := fun e => hasDerivAt_belief hpi hp hpd hpP hg0 hs2i.abs hb hqd hq'b hς hc1 hlo hhi hqi e
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
  · exact fun e _ => (hd e).continuousAt.continuousWithinAt
  · intro e he
    rw [interior_Icc] at he
    rw [(hd e).deriv]
    refine belief_deriv_neg hpi hp hpd hpP hp' hs1 hs1b hs2i hΩ hqd hq'b hς hc1 hlo hhi hqi hSς e
      (lt_of_le_of_lt ?_ hcond)
    have hc2 : 0 < c2 := c2_pos hc1 hlo hhi
    have hL2 : 0 ≤ L2 := by
      have := hs1 1 0; norm_num at this; linarith [abs_nonneg (s1 1 - s1 0)]
    have hΩ0 : 0 ≤ Ω := (integral_nonneg fun t => abs_nonneg (s2 t)).trans hΩ
    have hle : |e| ≤ E0 := abs_le.2 ⟨he.1.le, he.2.le⟩
    gcongr

end neg

end

end ReputationExit.QS


/-!
# QS3: crude dominance of the Laplacian belief outside a window, and single crossing in `e`.
-/

namespace ReputationExit.QS

open MeasureTheory Set Filter Topology Real ReputationExit.FX

noncomputable section

section dom

variable {p p' s1 s2 q q' : ℝ → ℝ} {Q' ς c1 c2 S P L2 Ω : ℝ}

variable (hpi : Integrable p) (hp : ∀ t, 0 < p t) (hpd : ∀ t, HasDerivAt p (p' t) t)
  (hpP : ∀ t, p t ≤ P) (hp' : ∀ t, p' t = p t * (s1 t + s2 t))
  (hs1 : ∀ t t', |s1 t - s1 t'| ≤ L2 * |t - t'|) (hs1b : ∀ t, |s1 t| ≤ S)
  (hs2i : Integrable s2) (hΩ : ∫ t, |s2 t| ≤ Ω)
  (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
  (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))
  (hqi : Integrable q) (hSς : S * ς ≤ 1 / 4)

/-- The constant of the crude dominance bound. -/
def K1 (c1 c2 Ω : ℝ) : ℝ := 2 / 3 * (c2 / c1) ^ 2 * exp (3 * Ω + 5 / 4)

include hpi hp hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς in
lemma ZZ_lower (x θ : ℝ) :
    2 * ς * c1 * (p θ * exp (-(S * |x - θ| + Ω))) / (c2 / c1 * exp (5 / 4 + Ω)) ≤ ZZ p q ς x := by
  have hqc := q_cont hqd
  have hc2 : 0 < c2 := c2_pos hc1 hlo hhi
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hs1b 0)
  have hb : ∀ t, |p' t| ≤ (S + |s2 t|) * p t := by
    intro t
    rw [hp', abs_mul, abs_of_pos (hp t), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hs1b t])) (hp t).le
  have hrat : ∀ t θ, p t ≤ p θ * exp (S * |t - θ| + Ω) :=
    ratio_le hpd hp (fun t => abs_nonneg _) hs2i.abs hΩ hb
  have hsup := sup_le_ZZ hp hpi hqc hc1 hlo hhi hrat hς hS0 hSς x x
  simp only [sub_self, zero_div] at hsup
  have hq0 : c1 ≤ q 0 := by have := hlo 0; simpa using this
  have hpx : p θ * exp (-(S * |x - θ| + Ω)) ≤ p x := by
    have h := hrat θ x
    rw [abs_sub_comm] at h
    calc p θ * exp (-(S * |x - θ| + Ω)) ≤ p x * exp (S * |x - θ| + Ω) * exp (-(S * |x - θ| + Ω)) :=
          mul_le_mul_of_nonneg_right h (exp_pos _).le
      _ = p x := by rw [mul_assoc, ← exp_add]; simp
  have hK : 0 < c2 / c1 * exp (5 / 4 + Ω) := by positivity
  rw [div_le_iff₀ hK]
  have h1 : c1 * (p θ * exp (-(S * |x - θ| + Ω))) ≤ p x * q 0 := by
    have := (hp x).le
    calc c1 * (p θ * exp (-(S * |x - θ| + Ω))) ≤ q 0 * p x :=
          mul_le_mul hq0 hpx (by have := hp θ; positivity) (by linarith)
      _ = p x * q 0 := by ring
  have h2 := mul_le_mul_of_nonneg_left (h1.trans hsup) (by positivity : (0:ℝ) ≤ 2 * ς)
  have e : 2 * ς * (c2 / c1 * exp (5 / 4 + Ω) / (2 * ς) * ZZ p q ς x) =
      ZZ p q ς x * (c2 / c1 * exp (5 / 4 + Ω)) := by field_simp
  rw [e] at h2
  linarith

include hpi hp hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς in
/-- For `e ≤ 0` the belief is close to one. -/
lemma belief_lower (e : ℝ) (he : e ≤ 0) :
    1 - K1 c1 c2 Ω * exp (-(3 / 4 * |e|)) ≤
      NN p q ς (yy q ς e) (Qc q e) / ZZ p q ς (yy q ς e) := by
  have hqc := q_cont hqd
  have hc2 : 0 < c2 := c2_pos hc1 hlo hhi
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hs1b 0)
  have hb : ∀ t, |p' t| ≤ (S + |s2 t|) * p t := by
    intro t
    rw [hp', abs_mul, abs_of_pos (hp t), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hs1b t])) (hp t).le
  have hrat : ∀ t θ, p t ≤ p θ * exp (S * |t - θ| + Ω) :=
    ratio_le hpd hp (fun t => abs_nonneg _) hs2i.abs hΩ hb
  set x := yy q ς e
  set θ := Qc q e
  have hxθ : (x - θ) / ς = e := yy_sub hς e
  have hxθ' : x - θ = ς * e := by field_simp at hxθ; linarith
  have hle : x ≤ θ := by nlinarith
  have hU := UU_le hp hpi hqc hc1 hlo hhi hrat hς hSς hle
  have hZ := ZZ_lower hpi hp hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς x θ
  have hsplit : NN p q ς x θ + UU p q ς x θ = ZZ p q ς x :=
    intervalIntegral.integral_Iic_add_Ioi (pq_int hpi hqc hc1 hlo hhi x).integrableOn
      (pq_int hpi hqc hc1 hlo hhi x).integrableOn
  have hpθ := hp θ
  have hZpos : 0 < ZZ p q ς x := lt_of_lt_of_le (by positivity) hZ
  have he' : |e| = -e := abs_of_nonpos he
  have h1 : (θ - x) / ς = |e| := by rw [he']; field_simp; linarith
  have h2 : |x - θ| = ς * |e| := by rw [hxθ', abs_mul, abs_of_pos hς]
  rw [h1] at hU
  rw [h2] at hZ
  -- U / Z ≤ K1 e^{-3|e|/4}
  have hUZ : UU p q ς x θ ≤ K1 c1 c2 Ω * exp (-(3 / 4 * |e|)) * ZZ p q ς x := by
    refine hU.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ (by unfold K1; positivity))
    unfold K1
    have hSe : S * (ς * |e|) ≤ 1 / 4 * |e| := by
      have := mul_le_mul_of_nonneg_right hSς (abs_nonneg e); nlinarith
    have hexp : exp (-|e|) ≤ exp (-(3 / 4 * |e|)) * exp (-(S * (ς * |e|) + Ω)) * exp Ω := by
      rw [← exp_add, ← exp_add]; apply exp_le_exp.2; linarith
    have hc1' := hc1
    rw [show 2 / 3 * (c2 / c1) ^ 2 * exp (3 * Ω + 5 / 4) * exp (-(3 / 4 * |e|)) *
        (2 * ς * c1 * (p θ * exp (-(S * (ς * |e|) + Ω))) / (c2 / c1 * exp (5 / 4 + Ω))) =
        4 / 3 * ς * (p θ * exp Ω * c2 * (exp (-(3 / 4 * |e|)) * exp (-(S * (ς * |e|) + Ω)) * exp Ω))
        by
          have h3 : exp (3 * Ω + 5 / 4) = exp Ω * exp Ω * exp (5 / 4 + Ω) := by
            rw [← exp_add, ← exp_add]; ring_nf
          rw [h3]; field_simp; norm_num]
    gcongr
  rw [le_div_iff₀ hZpos]
  nlinarith

include hpi hp hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς in
/-- For `e ≥ 0` the belief is close to zero. -/
lemma belief_upper (e : ℝ) (he : 0 ≤ e) :
    NN p q ς (yy q ς e) (Qc q e) / ZZ p q ς (yy q ς e) ≤ K1 c1 c2 Ω * exp (-(3 / 4 * |e|)) := by
  have hqc := q_cont hqd
  have hc2 : 0 < c2 := c2_pos hc1 hlo hhi
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hs1b 0)
  have hb : ∀ t, |p' t| ≤ (S + |s2 t|) * p t := by
    intro t
    rw [hp', abs_mul, abs_of_pos (hp t), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hs1b t])) (hp t).le
  have hrat : ∀ t θ, p t ≤ p θ * exp (S * |t - θ| + Ω) :=
    ratio_le hpd hp (fun t => abs_nonneg _) hs2i.abs hΩ hb
  set x := yy q ς e
  set θ := Qc q e
  have hxθ : (x - θ) / ς = e := yy_sub hς e
  have hxθ' : x - θ = ς * e := by field_simp at hxθ; linarith
  have hle : θ ≤ x := by nlinarith
  have hN := NN_le hp hpi hqc hc1 hlo hhi hrat hς hSς hle
  have hZ := ZZ_lower hpi hp hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς x θ
  have hpθ := hp θ
  have hZpos : 0 < ZZ p q ς x := lt_of_lt_of_le (by positivity) hZ
  have he' : |e| = e := abs_of_nonneg he
  have h2 : |x - θ| = ς * |e| := by rw [hxθ', abs_mul, abs_of_pos hς]
  rw [hxθ, ← he'] at hN
  rw [h2] at hZ
  have hNZ : NN p q ς x θ ≤ K1 c1 c2 Ω * exp (-(3 / 4 * |e|)) * ZZ p q ς x := by
    refine hN.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ (by unfold K1; positivity))
    unfold K1
    have hSe : S * (ς * |e|) ≤ 1 / 4 * |e| := by
      have := mul_le_mul_of_nonneg_right hSς (abs_nonneg e); nlinarith
    have hexp : exp (-|e|) ≤ exp (-(3 / 4 * |e|)) * exp (-(S * (ς * |e|) + Ω)) * exp Ω := by
      rw [← exp_add, ← exp_add]; apply exp_le_exp.2; linarith
    rw [show 2 / 3 * (c2 / c1) ^ 2 * exp (3 * Ω + 5 / 4) * exp (-(3 / 4 * |e|)) *
        (2 * ς * c1 * (p θ * exp (-(S * (ς * |e|) + Ω))) / (c2 / c1 * exp (5 / 4 + Ω))) =
        4 / 3 * ς * (p θ * exp Ω * c2 * (exp (-(3 / 4 * |e|)) * exp (-(S * (ς * |e|) + Ω)) * exp Ω))
        by
          have h3 : exp (3 * Ω + 5 / 4) = exp Ω * exp Ω * exp (5 / 4 + Ω) := by
            rw [← exp_add, ← exp_add]; ring_nf
          rw [h3]; field_simp; norm_num]
    gcongr
  rw [div_le_iff₀ hZpos]
  linarith

/-- Single crossing in `e` from strict decrease on a window and dominance outside it. -/
lemma crossing_e {H : ℝ → ℝ} {E0 ℓ : ℝ} (hE0 : 0 ≤ E0) (hc : Continuous H)
    (hanti : StrictAntiOn H (Icc (-E0) E0)) (hL : ∀ e ≤ -E0, ℓ < H e) (hR : ∀ e, E0 ≤ e → H e < ℓ) :
    ∃ es, (∀ e < es, ℓ < H e) ∧ (∀ e, es < e → H e < ℓ) := by
  have h1 := hL (-E0) le_rfl
  have h2 := hR E0 le_rfl
  obtain ⟨es, hes, hHe⟩ := intermediate_value_Icc' (show -E0 ≤ E0 by linarith) hc.continuousOn
    ⟨h2.le, h1.le⟩
  refine ⟨es, fun e he => ?_, fun e he => ?_⟩
  · by_cases h : e ≤ -E0
    · exact hL e h
    · push_neg at h
      have := hanti ⟨h.le, by linarith [hes.2]⟩ hes he
      linarith
  · by_cases h : E0 ≤ e
    · exact hR e h
    · push_neg at h
      have := hanti hes ⟨by linarith [hes.1], h.le⟩ he
      linarith

end dom

end

end ReputationExit.QS


/-!
# QS4: quantitative single crossing of the cutoff gain in the regime game.
-/

namespace ReputationExit.QS

open MeasureTheory Set Filter Topology Real ReputationExit.FX

noncomputable section

lemma attack_cutoff' (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (x θ : ℝ) :
    G.attackMass ς (RegimeGame.cutoff x).1 θ = Qc G.q ((x - θ) / ς) := by
  unfold RegimeGame.attackMass RegimeGame.cutoff Qc
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
  congr 1; funext e
  simp only [Set.indicator, Set.mem_Iio]
  have : θ + ς * e < x ↔ e < (x - θ) / ς := by
    rw [lt_div_iff₀ hς]; constructor <;> intro h <;> linarith
  by_cases h : e < (x - θ) / ς
  · rw [if_pos (this.2 h), if_pos h, one_mul]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h, zero_mul]

lemma Qc_mono {q : ℝ → ℝ} (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e) : Monotone (Qc q) := by
  intro a b hab
  have h := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (f := q) (a := a) (b := b)
    hqi.integrableOn hqi.integrableOn
  have : 0 ≤ ∫ u in a..b, q u := intervalIntegral.integral_nonneg hab (fun u _ => hq0 u)
  unfold Qc; linarith

lemma Qc_le {q : ℝ → ℝ} (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∫ e, q e = 1) (e : ℝ) :
    Qc q e ≤ 1 := by
  rw [← hq1]; exact setIntegral_le_integral hqi (Eventually.of_forall hq0)

lemma Qc_nonneg' {q : ℝ → ℝ} (hq0 : ∀ e, 0 ≤ q e) (e : ℝ) : 0 ≤ Qc q e :=
  setIntegral_nonneg measurableSet_Iic fun u _ => hq0 u

lemma yy_strictMono {q : ℝ → ℝ} {ς : ℝ} (hς : 0 < ς) (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e) :
    StrictMono (yy q ς) := by
  intro a b hab
  unfold yy
  have := Qc_mono hqi hq0 hab.le
  nlinarith

lemma yy_surj {q : ℝ → ℝ} {ς : ℝ} (hς : 0 < ς) (hqc : Continuous q) (hqi : Integrable q)
    (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∫ e, q e = 1) (y : ℝ) : ∃ e, yy q ς e = y := by
  have hc : Continuous (yy q ς) :=
    continuous_iff_continuousAt.2 fun e => (yy_hasDerivAt (ς := ς) hqc hqi e).continuousAt
  have h1 : yy q ς ((y - 1) / ς) ≤ y := by
    unfold yy; have := Qc_le hqi hq0 hq1 ((y - 1) / ς); field_simp; linarith
  have h2 : y ≤ yy q ς (y / ς) := by
    unfold yy; have := Qc_nonneg' hq0 (y / ς); field_simp; linarith
  have hle : (y - 1) / ς ≤ y / ς := div_le_div_of_nonneg_right (by linarith) hς.le
  obtain ⟨e, -, he⟩ := intermediate_value_Icc hle hc.continuousOn ⟨h1, h2⟩
  exact ⟨e, he⟩

/-- The regime-change threshold of the cutoff `y(e)` is `Q(e)`. -/
lemma theta_yy (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqi : Integrable G.q)
    (hq0 : ∀ e, 0 ≤ G.q e) (θh : ℝ → ℝ)
    (hθh : ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x) (e : ℝ) :
    θh (yy G.q ς e) = Qc G.q e := by
  apply le_antisymm
  · by_contra hlt
    push_neg at hlt
    have h := (hθh (yy G.q ς e) (θh (yy G.q ς e))).2 le_rfl
    rw [attack_cutoff' G hς] at h
    have hyy : yy G.q ς e = Qc G.q e + ς * e := rfl
    have : (yy G.q ς e - θh (yy G.q ς e)) / ς ≤ e := by
      rw [div_le_iff₀ hς]; linarith
    have := Qc_mono hqi hq0 this
    linarith
  · refine (hθh (yy G.q ς e) (Qc G.q e)).1 ?_
    rw [attack_cutoff' G hς, yy_sub hς]

lemma cdf_eq' (G : RegimeGame) (ς x θ : ℝ) :
    G.condCdfTheta ς x θ = NN G.p G.q ς x θ / ZZ G.p G.q ς x := by
  unfold RegimeGame.condCdfTheta RegimeGame.postDensity NN ZZ
  rw [integral_div]
  rfl

section main

variable {p' s1 s2 q' : ℝ → ℝ} {Q' c1 c2 S P L2 Ω : ℝ}

/-- **Quantitative single crossing of the cutoff gain.** -/
theorem single_crossing_quant (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (hpd : ∀ t, HasDerivAt G.p (p' t) t) (hpP : ∀ t, G.p t ≤ P)
    (hp' : ∀ t, p' t = G.p t * (s1 t + s2 t))
    (hs1 : ∀ t t', |s1 t - s1 t'| ≤ L2 * |t - t'|) (hs1b : ∀ t, |s1 t| ≤ S)
    (hs2i : Integrable s2) (hΩ : ∫ t, |s2 t| ≤ Ω)
    (hqd : ∀ e, HasDerivAt G.q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q')
    (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ G.q e) (hhi : ∀ e, G.q e ≤ c2 * exp (-|e|))
    (hSς : S * ς ≤ 1 / 4) {E0 : ℝ} (hE0 : 0 ≤ E0)
    (hcond : (c2 + ς) * c2 * exp (Ω + 2 * E0) * (15 * L2 * ς + Ω / ς) < c1)
    {c : ℝ} (hc : 0 < c)
    (hlev1 : K1 c1 c2 Ω * exp (-(3 / 4 * E0)) < c / (1 + c))
    (hlev2 : c / (1 + c) < 1 - K1 c1 c2 Ω * exp (-(3 / 4 * E0))) :
    ∃ xs : ℝ, (∀ y < xs, 0 < G.gain ς c (RegimeGame.cutoff y).1 y) ∧
      (∀ y, xs < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0) := by
  obtain ⟨hqc, -, hqpos, hppos, -, -, hqi, hq1, hpi, -⟩ := id hA3
  have hq0 : ∀ e, 0 ≤ G.q e := fun e => (hqpos e).le
  obtain ⟨θh, -, hθh⟩ := ReputationExit.cutoff_threshold G hς hqpos hqi hq1
  obtain ⟨hgform, -⟩ := ReputationExit.gain_cutoff_monotone G hς hA3 θh hθh
  set H : ℝ → ℝ := fun e => NN G.p G.q ς (yy G.q ς e) (Qc G.q e) / ZZ G.p G.q ς (yy G.q ς e)
    with hH
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hs1b 0)
  have hb : ∀ t, |p' t| ≤ (S + |s2 t|) * G.p t := by
    intro t
    rw [hp', abs_mul, abs_of_pos (hppos t), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hs1b t])) (hppos t).le
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun e =>
    (hasDerivAt_belief hpi hppos hpd hpP (fun t => abs_nonneg (s2 t)) hs2i.abs hb hqd hq'b hς hc1
      hlo hhi hqi e).continuousAt
  have hanti := belief_strictAnti hpi hppos hpd hpP hp' hs1 hs1b hs2i hΩ hqd hq'b hς hc1 hlo hhi hqi
    hSς E0 hcond
  have hexp : ∀ e, E0 ≤ |e| → K1 c1 c2 Ω * exp (-(3 / 4 * |e|)) ≤ K1 c1 c2 Ω * exp (-(3 / 4 * E0)) := by
    intro e he
    apply mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (by unfold K1; positivity)
  have hL : ∀ e ≤ -E0, c / (1 + c) < H e := by
    intro e he
    have h1 := belief_lower hpi hppos hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς e (by linarith)
    have h2 := hexp e (by rw [abs_of_nonpos (by linarith)]; linarith)
    simp only [hH]; linarith
  have hR : ∀ e, E0 ≤ e → H e < c / (1 + c) := by
    intro e he
    have h1 := belief_upper hpi hppos hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς e (by linarith)
    have h2 := hexp e (by rw [abs_of_nonneg (by linarith)]; linarith)
    simp only [hH]; linarith
  obtain ⟨es, hlt, hgt⟩ := crossing_e hE0 hHc hanti hL hR
  have hgain : ∀ e, G.gain ς c (RegimeGame.cutoff (yy G.q ς e)).1 (yy G.q ς e) =
      (1 + c) * (H e - c / (1 + c)) := by
    intro e
    rw [hgform, theta_yy G hς hqi hq0 θh hθh, cdf_eq']
    simp only [hH]; field_simp
  have hmono := yy_strictMono (q := G.q) hς hqi hq0
  refine ⟨yy G.q ς es, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨e, rfl⟩ := yy_surj hς hqc hqi hq0 hq1 y
    rw [hgain]
    have := hlt e (hmono.lt_iff_lt.1 hy)
    have : 0 < H e - c / (1 + c) := by linarith
    positivity
  · obtain ⟨e, rfl⟩ := yy_surj hς hqc hqi hq0 hq1 y
    rw [hgain]
    have := hgt e (hmono.lt_iff_lt.1 hy)
    have : H e - c / (1 + c) < 0 := by linarith
    exact mul_neg_of_pos_of_neg (by linarith) this

end main

end

end ReputationExit.QS


/-!
# CF1: the signed posterior mass `D(y,θ) = 2 ∫_{t ≤ θ} f q((y-t)/ς) - ∫ f q((y-t)/ς)`.
-/

namespace ReputationExit.CF

open MeasureTheory Set Filter Topology Real
open ReputationExit.QS

noncomputable section

/-- The signed mass. -/
def DD (f q : ℝ → ℝ) (ς y θ : ℝ) : ℝ :=
  2 * (∫ t in Iic θ, f t * q ((y - t) / ς)) - ∫ t, f t * q ((y - t) / ς)

section noise
variable {q : ℝ → ℝ} {ς : ℝ} (hqc : Continuous q) (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e)
  (hq1 : ∫ e, q e = 1) (hς : 0 < ς)

include hqc hqi hς in
lemma hasDerivAt_Qcs (y t : ℝ) :
    HasDerivAt (fun t => -(ς * Qc q ((y - t) / ς))) (q ((y - t) / ς)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (y - t) / ς) (-1 / ς) t := by
    have := ((hasDerivAt_id t).const_sub y).div_const ς
    simpa [neg_div] using this
  have h2 := ((Qc_hasDerivAt hqc hqi ((y - t) / ς)).comp t h1).const_mul ς
  have h3 := h2.neg
  refine h3.congr_deriv ?_
  field_simp

include hqc hqi hς in
lemma qs_int (y : ℝ) : Integrable (fun t => q ((y - t) / ς)) := by
  have h1 : Integrable (fun t => q (t / ς)) := hqi.comp_div hς.ne'
  have := h1.comp_sub_left y
  exact this

include hqc hqi hς in
lemma int_qs (y : ℝ) : ∫ t, q ((y - t) / ς) = ς * ∫ e, q e := by
  have h1 : ∫ t, q ((y - t) / ς) = ∫ t, q (t / ς) := integral_sub_left_eq_self (fun t => q (t / ς)) _ y
  rw [h1, Measure.integral_comp_div (fun t => q t) ς, abs_of_pos hς, smul_eq_mul]

include hqc hqi hς in
lemma int_qs_Ioc (y a b : ℝ) (hab : a ≤ b) :
    ∫ t in Ioc a b, q ((y - t) / ς) = ς * (Qc q ((y - a) / ς) - Qc q ((y - b) / ς)) := by
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(ς * Qc q ((y - t) / ς)))
      (fun t _ => hasDerivAt_Qcs hqc hqi hς y t)
      ((qs_int hqc hqi hς y).intervalIntegrable)]
  ring

include hqc hqi hq0 hq1 hς in
lemma int_qs_Iic (y θ : ℝ) :
    ∫ t in Iic θ, q ((y - t) / ς) = ς * (1 - Qc q ((y - θ) / ς)) := by
  have hlim : Tendsto (fun t => -(ς * Qc q ((y - t) / ς))) atBot (𝓝 (-(ς * 1))) := by
    have h1 : Tendsto (fun t : ℝ => (y - t) / ς) atBot atTop :=
      (tendsto_atTop_add_const_left _ y tendsto_neg_atBot_atTop |>.congr
        (fun t => by ring)).atTop_div_const hς
    have h2 : Tendsto (Qc q) atTop (𝓝 1) := by
      have := MeasureTheory.tendsto_setIntegral_of_monotone (μ := volume) (f := q)
        (s := fun x : ℝ => Iic x) (fun _ => measurableSet_Iic)
        (fun a b hab => Iic_subset_Iic.2 hab) hqi.integrableOn
      have hU : (⋃ x : ℝ, Iic x) = univ := by
        ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
        exact ⟨x, le_rfl⟩
      rw [hU, Measure.restrict_univ, hq1] at this
      exact this
    exact ((h2.comp h1).const_mul ς).neg
  have hint := (qs_int hqc hqi hς y).integrableOn (s := Iic θ)
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hasDerivAt_Qcs hqc hqi hς y t) hint hlim]
  ring

end noise

section weight
variable {f q : ℝ → ℝ} {ς Fb : ℝ} (hqc : Continuous q) (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e)
  (hq1 : ∫ e, q e = 1) (hς : 0 < ς) (hfc : Continuous f) (hfb : ∀ t, |f t| ≤ Fb)

include hqc hqi hς hfc hfb in
lemma fq_int (y : ℝ) : Integrable (fun t => f t * q ((y - t) / ς)) :=
  (qs_int hqc hqi hς y).bdd_mul hfc.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hfb t)

include hqc hqi hq0 hq1 hς hfc hfb in
/-- The value of `D` up to the oscillation of `f` around `θ`. -/
lemma DD_value (y θ : ℝ) :
    |DD f q ς y θ - f θ * (ς * (1 - 2 * Qc q ((y - θ) / ς)))| ≤
      ∫ t, |f t - f θ| * q ((y - t) / ς) := by
  have hI := fq_int hqc hqi hς hfc hfb y
  have hQ := qs_int hqc hqi hς y
  have hfθ : Integrable (fun t => (f t - f θ) * q ((y - t) / ς)) :=
    hI.sub (hQ.const_mul (f θ)) |>.congr (Eventually.of_forall fun t => by simp only [Pi.sub_apply]; ring)
  have e1 : ∫ t in Iic θ, f t * q ((y - t) / ς) =
      (∫ t in Iic θ, (f t - f θ) * q ((y - t) / ς)) + f θ * (ς * (1 - Qc q ((y - θ) / ς))) := by
    rw [← int_qs_Iic hqc hqi hq0 hq1 hς y θ, ← integral_const_mul, ← integral_add hfθ.integrableOn
      (hQ.const_mul _).integrableOn]
    congr 1; funext t; ring
  have e2 : ∫ t, f t * q ((y - t) / ς) =
      (∫ t, (f t - f θ) * q ((y - t) / ς)) + f θ * (ς * 1) := by
    rw [← hq1, ← int_qs hqc hqi hς y, ← integral_const_mul, ← integral_add hfθ (hQ.const_mul _)]
    congr 1; funext t; ring
  unfold DD
  rw [e1, e2]
  have hsplit : ∫ t, (f t - f θ) * q ((y - t) / ς) =
      (∫ t in Iic θ, (f t - f θ) * q ((y - t) / ς)) + ∫ t in Ioi θ, (f t - f θ) * q ((y - t) / ς) :=
    (intervalIntegral.integral_Iic_add_Ioi (b := θ) hfθ.integrableOn hfθ.integrableOn).symm
  rw [hsplit]
  have habs : ∀ s : Set ℝ, |∫ t in s, (f t - f θ) * q ((y - t) / ς)| ≤
      ∫ t in s, |f t - f θ| * q ((y - t) / ς) := fun s => by
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    congr 1; funext t; rw [abs_mul, abs_of_nonneg (hq0 _)]
  have hgi : Integrable (fun t => |f t - f θ| * q ((y - t) / ς)) :=
    hfθ.abs.congr (Eventually.of_forall fun t => by simp only [abs_mul, abs_of_nonneg (hq0 _)])
  have hsplit2 : ∫ t, |f t - f θ| * q ((y - t) / ς) =
      (∫ t in Iic θ, |f t - f θ| * q ((y - t) / ς)) + ∫ t in Ioi θ, |f t - f θ| * q ((y - t) / ς) :=
    (intervalIntegral.integral_Iic_add_Ioi (b := θ) hgi.integrableOn hgi.integrableOn).symm
  rw [hsplit2]
  have h1 := habs (Iic θ)
  have h2 := habs (Ioi θ)
  have : 2 * ((∫ t in Iic θ, (f t - f θ) * q ((y - t) / ς)) + f θ * (ς * (1 - Qc q ((y - θ) / ς)))) -
      ((∫ t in Iic θ, (f t - f θ) * q ((y - t) / ς)) + (∫ t in Ioi θ, (f t - f θ) * q ((y - t) / ς)) +
        f θ * (ς * 1)) - f θ * (ς * (1 - 2 * Qc q ((y - θ) / ς))) =
      (∫ t in Iic θ, (f t - f θ) * q ((y - t) / ς)) - ∫ t in Ioi θ, (f t - f θ) * q ((y - t) / ς) := by
    ring
  rw [this]
  calc _ ≤ |∫ t in Iic θ, (f t - f θ) * q ((y - t) / ς)| + |∫ t in Ioi θ, (f t - f θ) * q ((y - t) / ς)| :=
        abs_sub _ _
    _ ≤ _ := add_le_add h1 h2

end weight

section lin
variable {q : ℝ → ℝ} {ς y θ : ℝ}

lemma DD_add {f g : ℝ → ℝ} (hf : Integrable (fun t => f t * q ((y - t) / ς)))
    (hg : Integrable (fun t => g t * q ((y - t) / ς))) :
    DD (fun t => f t + g t) q ς y θ = DD f q ς y θ + DD g q ς y θ := by
  unfold DD
  have e1 : ∫ t in Iic θ, (f t + g t) * q ((y - t) / ς) =
      (∫ t in Iic θ, f t * q ((y - t) / ς)) + ∫ t in Iic θ, g t * q ((y - t) / ς) := by
    rw [← integral_add hf.integrableOn hg.integrableOn]; congr 1; funext t; ring
  have e2 : ∫ t, (f t + g t) * q ((y - t) / ς) =
      (∫ t, f t * q ((y - t) / ς)) + ∫ t, g t * q ((y - t) / ς) := by
    rw [← integral_add hf hg]; congr 1; funext t; ring
  rw [e1, e2]; ring

lemma DD_const_mul (c : ℝ) (f : ℝ → ℝ) :
    DD (fun t => c * f t) q ς y θ = c * DD f q ς y θ := by
  unfold DD
  simp_rw [mul_assoc, integral_const_mul]; ring

lemma DD_split {g : ℝ → ℝ} (hg : Integrable (fun t => g t * q ((y - t) / ς))) :
    DD g q ς y θ =
      (∫ t in Iic θ, g t * q ((y - t) / ς)) - ∫ t in Ioi θ, g t * q ((y - t) / ς) := by
  unfold DD
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := θ) hg.integrableOn hg.integrableOn]; ring

lemma DD_abs_le {g : ℝ → ℝ} (hq0 : ∀ e, 0 ≤ q e)
    (hg : Integrable (fun t => g t * q ((y - t) / ς))) :
    |DD g q ς y θ| ≤ ∫ t, |g t| * q ((y - t) / ς) := by
  rw [DD_split hg]
  have habs : ∀ s : Set ℝ, |∫ t in s, g t * q ((y - t) / ς)| ≤
      ∫ t in s, |g t| * q ((y - t) / ς) := fun s => by
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    congr 1; funext t; rw [abs_mul, abs_of_nonneg (hq0 _)]
  have hgi : Integrable (fun t => |g t| * q ((y - t) / ς)) :=
    hg.abs.congr (Eventually.of_forall fun t => by simp only [abs_mul, abs_of_nonneg (hq0 _)])
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := θ) hgi.integrableOn hgi.integrableOn]
  calc _ ≤ |∫ t in Iic θ, g t * q ((y - t) / ς)| + |∫ t in Ioi θ, g t * q ((y - t) / ς)| :=
        abs_sub _ _
    _ ≤ _ := add_le_add (habs _) (habs _)

lemma DD_left {g : ℝ → ℝ} (hg : Integrable (fun t => g t * q ((y - t) / ς)))
    (hsupp : ∀ t, θ < t → g t = 0) : DD g q ς y θ = ∫ t, g t * q ((y - t) / ς) := by
  rw [DD_split hg]
  have h0 : ∫ t in Ioi θ, g t * q ((y - t) / ς) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht; rw [hsupp t ht, zero_mul]
  rw [h0, sub_zero, ← intervalIntegral.integral_Iic_add_Ioi (b := θ) hg.integrableOn
    hg.integrableOn, h0, add_zero]

end lin

section tails
variable {q : ℝ → ℝ} {ς : ℝ} (hqc : Continuous q) (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e)
  (hq1 : ∫ e, q e = 1) (hς : 0 < ς)

include hqc hqi hq0 hq1 hς in
lemma int_qs_Ioi (y b : ℝ) : ∫ t in Ioi b, q ((y - t) / ς) = ς * Qc q ((y - b) / ς) := by
  have h := intervalIntegral.integral_Iic_add_Ioi (b := b) (qs_int hqc hqi hς y).integrableOn
    (qs_int hqc hqi hς y).integrableOn
  rw [int_qs hqc hqi hς y, int_qs_Iic hqc hqi hq0 hq1 hς y b, hq1] at h
  unfold Qc at *
  linarith

include hqc hqi hq0 hq1 hς in
/-- Integral bound from a pointwise bound `|g| ≤ B0 + B1·1_{t ≤ a} + B1·1_{t > b}`. -/
lemma int_pw_bound {g : ℝ → ℝ} (hgc : Continuous g) (y a b B0 B1 : ℝ) (hB1 : 0 ≤ B1)
    (hg : ∀ t, |g t| ≤ B0 + B1 * (Iic a).indicator 1 t + B1 * (Ioi b).indicator 1 t) :
    ∫ t, |g t| * q ((y - t) / ς) ≤
      B0 * ς + B1 * (ς * (1 - Qc q ((y - a) / ς))) + B1 * (ς * Qc q ((y - b) / ς)) := by
  have hQ := qs_int hqc hqi hς y
  have hA : Integrable (fun t => (Iic a).indicator (fun t => q ((y - t) / ς)) t) :=
    hQ.indicator measurableSet_Iic
  have hB : Integrable (fun t => (Ioi b).indicator (fun t => q ((y - t) / ς)) t) :=
    hQ.indicator measurableSet_Ioi
  have hR : Integrable (fun t => B0 * q ((y - t) / ς) +
      B1 * (Iic a).indicator (fun t => q ((y - t) / ς)) t +
      B1 * (Ioi b).indicator (fun t => q ((y - t) / ς)) t) :=
    ((hQ.const_mul B0).add (hA.const_mul B1)).add (hB.const_mul B1)
  have hle : ∀ t, |g t| * q ((y - t) / ς) ≤ B0 * q ((y - t) / ς) +
      B1 * (Iic a).indicator (fun t => q ((y - t) / ς)) t +
      B1 * (Ioi b).indicator (fun t => q ((y - t) / ς)) t := by
    intro t
    have h1 := mul_le_mul_of_nonneg_right (hg t) (hq0 ((y - t) / ς))
    have e1 : (Iic a).indicator (fun t => q ((y - t) / ς)) t =
        (Iic a).indicator 1 t * q ((y - t) / ς) := by
      by_cases ht : t ∈ Iic a
      · simp [indicator_of_mem ht]
      · simp [indicator_of_notMem ht]
    have e2 : (Ioi b).indicator (fun t => q ((y - t) / ς)) t =
        (Ioi b).indicator 1 t * q ((y - t) / ς) := by
      by_cases ht : t ∈ Ioi b
      · simp [indicator_of_mem ht]
      · simp [indicator_of_notMem ht]
    rw [e1, e2]; nlinarith
  have hgi : Integrable (fun t => |g t| * q ((y - t) / ς)) := by
    refine hR.mono' ((hgc.abs.mul (hqc.comp ((continuous_const.sub continuous_id).div_const ς))
      ).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hq0 _))]
    exact hle t
  calc ∫ t, |g t| * q ((y - t) / ς) ≤ ∫ t, (B0 * q ((y - t) / ς) +
      B1 * (Iic a).indicator (fun t => q ((y - t) / ς)) t +
      B1 * (Ioi b).indicator (fun t => q ((y - t) / ς)) t) := integral_mono hgi hR hle
    _ = _ := by
      rw [integral_add (by exact (hQ.const_mul B0).add (hA.const_mul B1))
          (by exact hB.const_mul B1),
        integral_add (by exact hQ.const_mul B0) (by exact hA.const_mul B1), integral_const_mul,
        integral_const_mul, integral_const_mul, integral_indicator measurableSet_Iic,
        integral_indicator measurableSet_Ioi, int_qs hqc hqi hς y, hq1,
        int_qs_Iic hqc hqi hq0 hq1 hς y a, int_qs_Ioi hqc hqi hq0 hq1 hς y b]
      ring

end tails

section var
variable {f q : ℝ → ℝ} {ς Fb : ℝ} (hqc : Continuous q) (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e)
  (hς : 0 < ς) (hfc : Continuous f) (hfb : ∀ t, |f t| ≤ Fb)

include hqc hqi hq0 hς hfc hfb in
/-- Variation of `D` under a joint translation of signal and threshold. -/
lemma DD_var (y Δ θ θ' Fl : ℝ) (hθ' : θ' ≤ θ + Δ) (hFl : ∀ t ∈ Ioc θ' (θ + Δ), |f t| ≤ Fl) :
    |DD f q ς (y + Δ) θ' - DD f q ς y θ| ≤
      3 * (∫ t, |f (t + Δ) - f t| * q ((y - t) / ς)) +
        2 * (Fl * (ς * (Qc q ((y + Δ - θ') / ς) - Qc q ((y - θ) / ς)))) := by
  set F : ℝ → ℝ := fun t => f t * q ((y + Δ - t) / ς) with hF
  have hFi : Integrable F := fq_int hqc hqi hς hfc hfb (y + Δ)
  have hsh : ∀ s, F (s + Δ) = f (s + Δ) * q ((y - s) / ς) := fun s => by
    simp only [hF]; congr 3; ring
  have hfΔc : Continuous (fun t => f (t + Δ)) := hfc.comp (continuous_id.add continuous_const)
  have hGi : Integrable (fun s => f (s + Δ) * q ((y - s) / ς)) :=
    fq_int hqc hqi hς hfΔc (fun t => hfb (t + Δ)) y
  have hHi : Integrable (fun s => f s * q ((y - s) / ς)) := fq_int hqc hqi hς hfc hfb y
  have T1 : ∫ t, F t = ∫ s, f (s + Δ) * q ((y - s) / ς) := by
    rw [← integral_add_right_eq_self F Δ]; simp_rw [hsh]
  have T2 : ∫ t in Iic (θ + Δ), F t = ∫ s in Iic θ, f (s + Δ) * q ((y - s) / ς) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      ← integral_add_right_eq_self _ Δ]
    congr 1; funext s
    by_cases hs : s ≤ θ
    · rw [indicator_of_mem (show s + Δ ∈ Iic (θ + Δ) from by simp only [mem_Iic]; linarith),
        indicator_of_mem (show s ∈ Iic θ from hs), hsh]
    · rw [indicator_of_notMem (show s + Δ ∉ Iic (θ + Δ) from by simp only [mem_Iic]; linarith),
        indicator_of_notMem (show s ∉ Iic θ from hs)]
  have T3 : ∫ t in Iic θ', F t = (∫ t in Iic (θ + Δ), F t) - ∫ t in Ioc θ' (θ + Δ), F t := by
    rw [← Iic_union_Ioc_eq_Iic hθ', setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hFi.integrableOn hFi.integrableOn]; ring
  have hdi : Integrable (fun s => (f (s + Δ) - f s) * q ((y - s) / ς)) :=
    (hGi.sub hHi).congr (Eventually.of_forall fun s => by simp only [Pi.sub_apply]; ring)
  have hadi : Integrable (fun s => |f (s + Δ) - f s| * q ((y - s) / ς)) :=
    hdi.abs.congr (Eventually.of_forall fun t => by simp only [abs_mul, abs_of_nonneg (hq0 _)])
  have key : DD f q ς (y + Δ) θ' - DD f q ς y θ =
      2 * (∫ s in Iic θ, (f (s + Δ) - f s) * q ((y - s) / ς)) -
        (∫ s, (f (s + Δ) - f s) * q ((y - s) / ς)) - 2 * ∫ t in Ioc θ' (θ + Δ), F t := by
    have hD : DD f q ς (y + Δ) θ' = 2 * (∫ t in Iic θ', F t) - ∫ t, F t := rfl
    rw [hD, T3, T2, T1]
    have i1 : ∫ s in Iic θ, (f (s + Δ) - f s) * q ((y - s) / ς) =
        (∫ s in Iic θ, f (s + Δ) * q ((y - s) / ς)) - ∫ s in Iic θ, f s * q ((y - s) / ς) := by
      rw [← integral_sub hGi.integrableOn hHi.integrableOn]; congr 1; funext s; ring
    have i2 : ∫ s, (f (s + Δ) - f s) * q ((y - s) / ς) =
        (∫ s, f (s + Δ) * q ((y - s) / ς)) - ∫ s, f s * q ((y - s) / ς) := by
      rw [← integral_sub hGi hHi]; congr 1; funext s; ring
    rw [i1, i2]; unfold DD; ring
  have b1 : |∫ s in Iic θ, (f (s + Δ) - f s) * q ((y - s) / ς)| ≤
      ∫ s, |f (s + Δ) - f s| * q ((y - s) / ς) := by
    refine (abs_integral_le_integral_abs).trans ?_
    have : ∫ s in Iic θ, |(f (s + Δ) - f s) * q ((y - s) / ς)| =
        ∫ s in Iic θ, |f (s + Δ) - f s| * q ((y - s) / ς) := by
      congr 1; funext t; rw [abs_mul, abs_of_nonneg (hq0 _)]
    rw [this]
    exact setIntegral_le_integral hadi (Eventually.of_forall fun t =>
      mul_nonneg (abs_nonneg _) (hq0 _))
  have b2 : |∫ s, (f (s + Δ) - f s) * q ((y - s) / ς)| ≤
      ∫ s, |f (s + Δ) - f s| * q ((y - s) / ς) := by
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    congr 1; funext t; rw [abs_mul, abs_of_nonneg (hq0 _)]
  have b3 : |∫ t in Ioc θ' (θ + Δ), F t| ≤
      Fl * (ς * (Qc q ((y + Δ - θ') / ς) - Qc q ((y - θ) / ς))) := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hQ := qs_int hqc hqi hς (y + Δ)
    have := setIntegral_mono_on hFi.abs.integrableOn (hQ.const_mul Fl).integrableOn
      measurableSet_Ioc (fun t ht => by
        simp only [hF, abs_mul, abs_of_nonneg (hq0 _)]
        exact mul_le_mul_of_nonneg_right (hFl t ht) (hq0 _))
    refine this.trans (le_of_eq ?_)
    rw [integral_const_mul, int_qs_Ioc hqc hqi hς (y + Δ) θ' (θ + Δ) hθ',
      show (y + Δ - (θ + Δ)) = y - θ by ring]
  rw [key]
  calc _ ≤ |2 * (∫ s in Iic θ, (f (s + Δ) - f s) * q ((y - s) / ς))| +
        |∫ s, (f (s + Δ) - f s) * q ((y - s) / ς)| + |2 * ∫ t in Ioc θ' (θ + Δ), F t| := by
        have := abs_sub (2 * (∫ s in Iic θ, (f (s + Δ) - f s) * q ((y - s) / ς)) -
          (∫ s, (f (s + Δ) - f s) * q ((y - s) / ς))) (2 * ∫ t in Ioc θ' (θ + Δ), F t)
        have := abs_sub (2 * (∫ s in Iic θ, (f (s + Δ) - f s) * q ((y - s) / ς)))
          (∫ s, (f (s + Δ) - f s) * q ((y - s) / ς))
        linarith
    _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_two]
        have := add_le_add (add_le_add (mul_le_mul_of_nonneg_left b1 two_pos.le) b2)
          (mul_le_mul_of_nonneg_left b3 two_pos.le)
        linarith

end var

end

end ReputationExit.CF


/-!
# CH1: the chirp noise `q(e) ∝ sech(e) (1 + a sin(K cosh e))`.
-/

namespace ReputationExit.CH

open MeasureTheory Set Filter Topology Real

noncomputable section

/-- Unnormalized chirp density. -/
def qu (a K : ℝ) (e : ℝ) : ℝ := (1 / cosh e) * (1 + a * sin (K * cosh e))

/-- Normalizing constant. -/
def Zc (a K : ℝ) : ℝ := ∫ e, qu a K e

/-- The chirp noise density. -/
def qc (a K : ℝ) (e : ℝ) : ℝ := qu a K e / Zc a K

/-- Its derivative. -/
def qc' (a K : ℝ) (e : ℝ) : ℝ :=
  (-(sinh e / cosh e ^ 2) * (1 + a * sin (K * cosh e)) +
    (1 / cosh e) * (a * (cos (K * cosh e) * (K * sinh e)))) / Zc a K

lemma cosh_ge_half_exp (e : ℝ) : exp |e| / 2 ≤ cosh e := by
  rw [cosh_eq]
  rcases le_total 0 e with h | h
  · rw [abs_of_nonneg h]; linarith [exp_pos (-e)]
  · rw [abs_of_nonpos h]; linarith [exp_pos e]

lemma cosh_le_exp (e : ℝ) : cosh e ≤ exp |e| := by
  rw [cosh_eq]
  rcases le_total 0 e with h | h
  · rw [abs_of_nonneg h]; have : exp (-e) ≤ exp e := exp_le_exp.2 (by linarith); linarith
  · rw [abs_of_nonpos h]; have : exp e ≤ exp (-e) := exp_le_exp.2 (by linarith); linarith

lemma sech_le (e : ℝ) : 1 / cosh e ≤ 2 * exp (-|e|) := by
  rw [div_le_iff₀ (cosh_pos e), exp_neg]
  have := cosh_ge_half_exp e
  have h := exp_pos |e|
  field_simp; linarith

lemma sech_ge (e : ℝ) : exp (-|e|) ≤ 1 / cosh e := by
  rw [le_div_iff₀ (cosh_pos e), exp_neg]
  have := cosh_le_exp e
  have h := exp_pos |e|
  rw [inv_mul_le_iff₀ h]; linarith

variable {a K : ℝ}

lemma qu_le (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) (e : ℝ) : qu a K e ≤ (1 + a) * (2 * exp (-|e|)) := by
  unfold qu
  have h1 : 1 + a * sin (K * cosh e) ≤ 1 + a := by
    have := sin_le_one (K * cosh e); nlinarith
  have h0 : 0 ≤ 1 / cosh e := (one_div_pos.2 (cosh_pos e)).le
  calc 1 / cosh e * (1 + a * sin (K * cosh e)) ≤ (2 * exp (-|e|)) * (1 + a) :=
        mul_le_mul (sech_le e) h1 (by nlinarith [neg_one_le_sin (K * cosh e)]) (by positivity)
    _ = (1 + a) * (2 * exp (-|e|)) := by ring

lemma qu_ge (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) (e : ℝ) : (1 - a) * exp (-|e|) ≤ qu a K e := by
  unfold qu
  have h1 : 1 - a ≤ 1 + a * sin (K * cosh e) := by
    have := neg_one_le_sin (K * cosh e); nlinarith
  calc (1 - a) * exp (-|e|) = exp (-|e|) * (1 - a) := by ring
    _ ≤ 1 / cosh e * (1 + a * sin (K * cosh e)) :=
        mul_le_mul (sech_ge e) h1 (by linarith) (one_div_pos.2 (cosh_pos e)).le

lemma qu_cont : Continuous (qu a K) := by
  unfold qu
  exact (continuous_const.div continuous_cosh fun e => (cosh_pos e).ne').mul
    (continuous_const.add (continuous_const.mul (continuous_sin.comp
      (continuous_const.mul continuous_cosh))))

lemma qu_nonneg (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) (e : ℝ) : 0 ≤ qu a K e :=
  le_trans (mul_nonneg (by linarith) (exp_pos _).le) (qu_ge ha ha1 e)

lemma qu_int (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) : Integrable (qu a K) := by
  obtain ⟨hi, -⟩ := ReputationExit.QS.two_sided_exp (b := 1) one_pos 0 ((1 + a) * 2)
  refine Integrable.mono' hi qu_cont.aestronglyMeasurable (Eventually.of_forall fun e => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (qu_nonneg ha ha1 e)]
  have := qu_le (K := K) ha ha1 e
  simp only [sub_zero, one_mul]
  linarith

lemma int_exp_abs : ∫ e, exp (-|e|) = 2 := by
  obtain ⟨-, hv⟩ := ReputationExit.QS.two_sided_exp (b := 1) one_pos 0 1
  simpa using hv

lemma int_exp_abs_int : Integrable (fun e : ℝ => exp (-|e|)) := by
  obtain ⟨hi, -⟩ := ReputationExit.QS.two_sided_exp (b := 1) one_pos 0 1
  simpa using hi

lemma Zc_ge (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) : 2 * (1 - a) ≤ Zc a K := by
  unfold Zc
  have h := integral_mono (int_exp_abs_int.const_mul (1 - a)) (qu_int (K := K) ha ha1)
    (fun e => qu_ge ha ha1 e)
  rw [integral_const_mul, int_exp_abs] at h
  linarith

lemma Zc_le (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) : Zc a K ≤ 4 * (1 + a) := by
  unfold Zc
  have h := integral_mono (qu_int (K := K) ha ha1) (int_exp_abs_int.const_mul ((1 + a) * 2))
    (fun e => by have := qu_le (K := K) ha ha1 e; simp only; linarith)
  rw [integral_const_mul, int_exp_abs] at h
  linarith

lemma Zc_pos (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) : 0 < Zc a K := by
  have := Zc_ge (K := K) ha ha1; linarith

lemma qc_lo (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) (e : ℝ) :
    (1 - a) / (4 * (1 + a)) * exp (-|e|) ≤ qc a K e := by
  unfold qc
  have hZ := Zc_pos (K := K) ha ha1
  rw [le_div_iff₀ hZ]
  have h1 := qu_ge (K := K) ha ha1 e
  have h2 := Zc_le (K := K) ha ha1
  have h3 : (1 - a) / (4 * (1 + a)) * exp (-|e|) * Zc a K ≤
      (1 - a) / (4 * (1 + a)) * exp (-|e|) * (4 * (1 + a)) :=
    mul_le_mul_of_nonneg_left h2 (by apply mul_nonneg; apply div_nonneg <;> linarith; positivity)
  have h4 : (1 - a) / (4 * (1 + a)) * exp (-|e|) * (4 * (1 + a)) = (1 - a) * exp (-|e|) := by
    field_simp
  linarith

lemma qc_hi (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) (e : ℝ) :
    qc a K e ≤ (1 + a) / (1 - a) * exp (-|e|) := by
  unfold qc
  have hZ := Zc_pos (K := K) ha ha1
  rw [div_le_iff₀ hZ]
  have h1 := qu_le (K := K) ha ha1 e
  have h2 := Zc_ge (K := K) ha ha1
  have h3 : (1 + a) / (1 - a) * exp (-|e|) * (2 * (1 - a)) ≤
      (1 + a) / (1 - a) * exp (-|e|) * Zc a K :=
    mul_le_mul_of_nonneg_left h2 (by apply mul_nonneg; apply div_nonneg <;> linarith; positivity)
  have hne : 1 - a ≠ 0 := by linarith
  have h5 : (1 + a) / (1 - a) * (1 - a) = 1 + a := div_mul_cancel₀ _ hne
  have h4 : (1 + a) / (1 - a) * exp (-|e|) * (2 * (1 - a)) = (1 + a) * (2 * exp (-|e|)) := by
    calc (1 + a) / (1 - a) * exp (-|e|) * (2 * (1 - a)) =
        (1 + a) / (1 - a) * (1 - a) * (2 * exp (-|e|)) := by ring
      _ = (1 + a) * (2 * exp (-|e|)) := by rw [h5]
  linarith

lemma qc_int (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) : Integrable (qc a K) :=
  (qu_int ha ha1).div_const _

lemma qc_one (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) : ∫ e, qc a K e = 1 := by
  unfold qc
  rw [integral_div]
  exact div_self (Zc_pos ha ha1).ne'

lemma qc_symm (e : ℝ) : qc a K (-e) = qc a K e := by
  unfold qc qu; rw [cosh_neg]

lemma qc_hasDerivAt (e : ℝ) : HasDerivAt (qc a K) (qc' a K e) e := by
  unfold qc qc' qu
  have h1 : HasDerivAt (fun e => 1 / cosh e) (-(sinh e / cosh e ^ 2)) e := by
    have := (Real.hasDerivAt_cosh e).inv (cosh_pos e).ne'
    have e1 : (fun e => 1 / cosh e) = cosh⁻¹ := by funext x; simp
    rw [e1, neg_div] at *; exact this
  have h2 : HasDerivAt (fun e => 1 + a * sin (K * cosh e)) (a * (cos (K * cosh e) * (K * sinh e))) e := by
    have h3 : HasDerivAt (fun e => K * cosh e) (K * sinh e) e := (Real.hasDerivAt_cosh e).const_mul K
    have h4 := (h3.sin).const_mul a
    simpa using h4.const_add 1
  exact ((h1.mul h2).div_const (Zc a K)).congr_deriv (by ring)

lemma qc'_cont : Continuous (qc' a K) := by
  unfold qc'
  refine Continuous.div_const ?_ _
  have hc : ∀ e, cosh e ≠ 0 := fun e => (cosh_pos e).ne'
  have hc2 : ∀ e, cosh e ^ 2 ≠ 0 := fun e => pow_ne_zero _ (hc e)
  refine Continuous.add ?_ ?_
  · exact (continuous_sinh.div (continuous_cosh.pow 2) hc2).neg.mul
      (continuous_const.add (continuous_const.mul (continuous_sin.comp
        (continuous_const.mul continuous_cosh))))
  · exact (continuous_const.div continuous_cosh hc).mul (continuous_const.mul
      ((continuous_cos.comp (continuous_const.mul continuous_cosh)).mul
        (continuous_const.mul continuous_sinh)))

lemma qc'_bound (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) (e : ℝ) :
    |qc' a K e| ≤ (2 + |K|) / (2 * (1 - a)) := by
  unfold qc'
  have hZ := Zc_pos (K := K) ha ha1
  rw [abs_div, abs_of_pos hZ, div_le_div_iff₀ hZ (by nlinarith)]
  have hcp := cosh_pos e
  have ht : |sinh e / cosh e| ≤ 1 := by
    rw [abs_div, abs_of_pos hcp, div_le_one hcp]
    have := cosh_sq e; nlinarith [abs_nonneg (sinh e), sq_abs (sinh e), cosh_pos e]
  have hs1 : |sinh e / cosh e ^ 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (pow_pos hcp 2), div_le_one (pow_pos hcp 2)]
    have h1 : 1 ≤ cosh e := Real.one_le_cosh e
    have : |sinh e| ≤ cosh e := by
      rw [abs_div, abs_of_pos hcp, div_le_one hcp] at ht; exact ht
    nlinarith
  have hA : |1 + a * sin (K * cosh e)| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sin_le_one (K * cosh e), neg_one_le_sin (K * cosh e)]
  have hB : |1 / cosh e * (a * (cos (K * cosh e) * (K * sinh e)))| ≤ |K| := by
    rw [show 1 / cosh e * (a * (cos (K * cosh e) * (K * sinh e))) =
      a * cos (K * cosh e) * K * (sinh e / cosh e) by field_simp]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha]
    have := abs_cos_le_one (K * cosh e)
    calc a * |cos (K * cosh e)| * |K| * |sinh e / cosh e| ≤ 1 * 1 * |K| * 1 := by
          gcongr; linarith
      _ = |K| := by ring
  calc |-(sinh e / cosh e ^ 2) * (1 + a * sin (K * cosh e)) +
        1 / cosh e * (a * (cos (K * cosh e) * (K * sinh e)))| * (2 * (1 - a))
      ≤ (2 + |K|) * (2 * (1 - a)) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        calc _ ≤ |-(sinh e / cosh e ^ 2) * (1 + a * sin (K * cosh e))| +
              |1 / cosh e * (a * (cos (K * cosh e) * (K * sinh e)))| := abs_add_le _ _
          _ ≤ 1 * 2 + |K| := by
              rw [abs_mul, abs_neg]; gcongr
          _ = 2 + |K| := by ring
    _ ≤ (2 + |K|) * Zc a K := by
        apply mul_le_mul_of_nonneg_left (Zc_ge ha ha1) (by positivity)

end

end ReputationExit.CH



namespace ReputationExit.PB

open MeasureTheory Set Filter Topology Asymptotics

noncomputable section

/-- A quadratic Taylor bound gives a derivative. -/
lemma hasDerivAt_of_quad {f : ℝ → ℝ} {f' x K : ℝ}
    (h : ∀ y, |f y - f x - f' * (y - x)| ≤ K * (y - x) ^ 2) : HasDerivAt f f' x := by
  rw [hasDerivAt_iff_isLittleO]
  have h1 : (fun y => f y - f x - (y - x) • f') =O[𝓝 x] (fun y => (y - x) ^ 2) := by
    refine IsBigO.of_bound K (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (y - x)), smul_eq_mul, mul_comm (y - x)]
    exact h y
  have h2 : (fun y : ℝ => (y - x) ^ 2) =o[𝓝 x] (fun y => y - x) := by
    have := (isLittleO_pow_id (𝕜 := ℝ) one_lt_two).comp_tendsto
      (show Tendsto (fun y : ℝ => y - x) (𝓝 x) (𝓝 0) by
        have := (continuous_id.sub continuous_const).tendsto x (f := fun y : ℝ => y - x)
        simpa using this)
    exact this
  exact h1.trans_isLittleO h2

/-- `ψ(x) = max(x,0)²`, a `C¹` function vanishing on `(-∞,0]`. -/
def psi (x : ℝ) : ℝ := max x 0 ^ 2

lemma psi_nonneg (x : ℝ) : 0 ≤ psi x := sq_nonneg _

lemma psi_of_nonpos {x : ℝ} (hx : x ≤ 0) : psi x = 0 := by
  unfold psi; rw [max_eq_right hx]; ring

lemma psi_of_nonneg {x : ℝ} (hx : 0 ≤ x) : psi x = x ^ 2 := by
  unfold psi; rw [max_eq_left hx]

lemma psi_quad (x y : ℝ) : |psi y - psi x - 2 * max x 0 * (y - x)| ≤ 1 * (y - x) ^ 2 := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [psi_of_nonneg hx, psi_of_nonneg hy, max_eq_left hx]
    have : y ^ 2 - x ^ 2 - 2 * x * (y - x) = (y - x) ^ 2 := by ring
    rw [this, abs_of_nonneg (sq_nonneg _)]; linarith
  · rw [psi_of_nonneg hx, psi_of_nonpos hy, max_eq_left hx]
    rw [abs_le]; constructor <;> nlinarith
  · rw [psi_of_nonpos hx, psi_of_nonneg hy, max_eq_right hx]
    rw [abs_le]; constructor <;> nlinarith
  · rw [psi_of_nonpos hx, psi_of_nonpos hy, max_eq_right hx]
    simp only [sub_self, mul_zero, zero_mul, abs_zero, one_mul]; exact sq_nonneg _

lemma psi_hasDeriv (x : ℝ) : HasDerivAt psi (2 * max x 0) x :=
  hasDerivAt_of_quad (psi_quad x)

lemma psi_diff : Differentiable ℝ psi := fun x => (psi_hasDeriv x).differentiableAt

lemma psi_cont : Continuous psi := psi_diff.continuous

/-- The bump `φ(v) = max(1-v²,0)²`, supported on `[-1,1]`. -/
def phi (v : ℝ) : ℝ := psi (1 - v ^ 2)

lemma phi_hasDeriv (v : ℝ) : HasDerivAt phi (2 * max (1 - v ^ 2) 0 * (-(2 * v))) v := by
  have h1 : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-(2 * v)) v := by
    have := ((hasDerivAt_pow 2 v).const_sub 1)
    simpa using this
  exact (psi_hasDeriv _).comp v h1

lemma phi_diff : Differentiable ℝ phi := fun v => (phi_hasDeriv v).differentiableAt

lemma phi_cont : Continuous phi := phi_diff.continuous

lemma phi_nonneg (v : ℝ) : 0 ≤ phi v := psi_nonneg _

lemma phi_le_one (v : ℝ) : phi v ≤ 1 := by
  unfold phi psi
  have h0 : 0 ≤ max (1 - v ^ 2) 0 := le_max_right _ _
  have h1 : max (1 - v ^ 2) 0 ≤ 1 := max_le (by nlinarith [sq_nonneg v]) zero_le_one
  nlinarith

lemma phi_zero_of {v : ℝ} (hv : 1 ≤ |v|) : phi v = 0 := by
  unfold phi
  apply psi_of_nonpos
  have : 1 ≤ v ^ 2 := by
    have := sq_abs v
    nlinarith [abs_nonneg v]
  linarith

lemma phi_ne_zero {v : ℝ} (h : phi v ≠ 0) : |v| < 1 := by
  by_contra h'
  exact h (phi_zero_of (not_lt.1 h'))

lemma phi_ge {v : ℝ} (hv : |v| ≤ 1 / 2) : 9 / 16 ≤ phi v := by
  unfold phi
  have hv2 : v ^ 2 ≤ 1 / 4 := by
    have := sq_abs v
    nlinarith [abs_nonneg v]
  rw [psi_of_nonneg (by linarith)]
  nlinarith

end

end ReputationExit.PB


/-!
# CN1: comb noise `q(e) ∝ sech(e) (1 + g(e))`, with `g = a (P(e) + P(-e))` a comb packet.
-/

namespace ReputationExit.CN

open MeasureTheory Set Filter Topology Real
open ReputationExit.CH

noncomputable section

/-! ## Generic perturbed sech noise -/

/-- Unnormalized density. -/
def qu (g : ℝ → ℝ) (e : ℝ) : ℝ := (1 / cosh e) * (1 + g e)

/-- Normalizing constant. -/
def Zn (g : ℝ → ℝ) : ℝ := ∫ e, qu g e

/-- The normalized density. -/
def qn (g : ℝ → ℝ) (e : ℝ) : ℝ := qu g e / Zn g

/-- Its derivative. -/
def qn' (g g' : ℝ → ℝ) (e : ℝ) : ℝ :=
  (-(sinh e / cosh e ^ 2) * (1 + g e) + (1 / cosh e) * g' e) / Zn g

variable {g g' : ℝ → ℝ} {b D : ℝ}

lemma qu_le (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b) (e : ℝ) :
    qu g e ≤ (1 + b) * (2 * exp (-|e|)) := by
  unfold qu
  have h0 : 0 ≤ 1 / cosh e := (one_div_pos.2 (cosh_pos e)).le
  have h1 := hgb e
  have h2 := hg0 e
  calc 1 / cosh e * (1 + g e) ≤ (2 * exp (-|e|)) * (1 + b) :=
        mul_le_mul (sech_le e) (by linarith) (by linarith) (by positivity)
    _ = (1 + b) * (2 * exp (-|e|)) := by ring

lemma qu_ge (hg0 : ∀ e, 0 ≤ g e) (e : ℝ) : exp (-|e|) ≤ qu g e := by
  unfold qu
  have h2 := hg0 e
  calc exp (-|e|) = exp (-|e|) * 1 := by ring
    _ ≤ 1 / cosh e * (1 + g e) :=
        mul_le_mul (sech_ge e) (by linarith) (by linarith) (one_div_pos.2 (cosh_pos e)).le

lemma qu_cont (hgc : Continuous g) : Continuous (qu g) := by
  unfold qu
  exact (continuous_const.div continuous_cosh fun e => (cosh_pos e).ne').mul
    (continuous_const.add hgc)

lemma qu_nonneg (hg0 : ∀ e, 0 ≤ g e) (e : ℝ) : 0 ≤ qu g e :=
  le_trans (exp_pos _).le (qu_ge hg0 e)

lemma qu_int (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b) :
    Integrable (qu g) := by
  obtain ⟨hi, -⟩ := ReputationExit.QS.two_sided_exp (b := 1) one_pos 0 ((1 + b) * 2)
  refine Integrable.mono' hi (qu_cont hgc).aestronglyMeasurable (Eventually.of_forall fun e => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (qu_nonneg hg0 e)]
  have := qu_le hg0 hgb e
  simp only [sub_zero, one_mul]
  linarith

lemma Zn_ge (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b) : 2 ≤ Zn g := by
  unfold Zn
  have h := integral_mono int_exp_abs_int (qu_int hgc hg0 hgb) (fun e => qu_ge hg0 e)
  rw [int_exp_abs] at h
  linarith

lemma Zn_le (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b) :
    Zn g ≤ 4 * (1 + b) := by
  unfold Zn
  have h := integral_mono (qu_int hgc hg0 hgb) (int_exp_abs_int.const_mul ((1 + b) * 2))
    (fun e => by have := qu_le hg0 hgb e; simp only; linarith)
  rw [integral_const_mul, int_exp_abs] at h
  linarith

lemma Zn_pos (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b) : 0 < Zn g := by
  have := Zn_ge hgc hg0 hgb; linarith

lemma qn_lo (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b) (e : ℝ) :
    1 / (4 * (1 + b)) * exp (-|e|) ≤ qn g e := by
  unfold qn
  have hZ := Zn_pos hgc hg0 hgb
  have hb : 0 ≤ b := le_trans (hg0 0) (hgb 0)
  rw [le_div_iff₀ hZ]
  have h1 := qu_ge hg0 e
  have h2 := Zn_le hgc hg0 hgb
  have h3 : 1 / (4 * (1 + b)) * exp (-|e|) * Zn g ≤
      1 / (4 * (1 + b)) * exp (-|e|) * (4 * (1 + b)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 1 / (4 * (1 + b)) * exp (-|e|) * (4 * (1 + b)) = exp (-|e|) := by
    field_simp
  linarith

lemma qn_hi (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b) (e : ℝ) :
    qn g e ≤ (1 + b) * exp (-|e|) := by
  unfold qn
  have hZ := Zn_pos hgc hg0 hgb
  have hb : 0 ≤ b := le_trans (hg0 0) (hgb 0)
  rw [div_le_iff₀ hZ]
  have h1 := qu_le hg0 hgb e
  have h2 := Zn_ge hgc hg0 hgb
  have h3 : (1 + b) * exp (-|e|) * 2 ≤ (1 + b) * exp (-|e|) * Zn g :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

lemma qn_int (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b) :
    Integrable (qn g) :=
  (qu_int hgc hg0 hgb).div_const _

lemma qn_one (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b) :
    ∫ e, qn g e = 1 := by
  unfold qn
  rw [integral_div]
  exact div_self (Zn_pos hgc hg0 hgb).ne'

lemma qn_symm (hgs : ∀ e, g (-e) = g e) (e : ℝ) : qn g (-e) = qn g e := by
  unfold qn qu; rw [cosh_neg, hgs]

lemma qn_hasDerivAt (hgd : ∀ e, HasDerivAt g (g' e) e) (e : ℝ) :
    HasDerivAt (qn g) (qn' g g' e) e := by
  unfold qn qn' qu
  have h1 : HasDerivAt (fun e => 1 / cosh e) (-(sinh e / cosh e ^ 2)) e := by
    have := (Real.hasDerivAt_cosh e).inv (cosh_pos e).ne'
    have e1 : (fun e => 1 / cosh e) = cosh⁻¹ := by funext x; simp
    rw [e1, neg_div] at *; exact this
  have h2 : HasDerivAt (fun e => 1 + g e) (g' e) e := (hgd e).const_add 1
  exact ((h1.mul h2).div_const (Zn g)).congr_deriv (by ring)

lemma qn'_cont (hgc : Continuous g) (hg'c : Continuous g') : Continuous (qn' g g') := by
  unfold qn'
  refine Continuous.div_const ?_ _
  have hc : ∀ e, cosh e ≠ 0 := fun e => (cosh_pos e).ne'
  have hc2 : ∀ e, cosh e ^ 2 ≠ 0 := fun e => pow_ne_zero _ (hc e)
  refine Continuous.add ?_ ?_
  · exact (continuous_sinh.div (continuous_cosh.pow 2) hc2).neg.mul
      (continuous_const.add hgc)
  · exact (continuous_const.div continuous_cosh hc).mul hg'c

lemma qn'_bound (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b)
    (hg'b : ∀ e, |g' e| ≤ D) (e : ℝ) : |qn' g g' e| ≤ (1 + b + D) / 2 := by
  unfold qn'
  have hZ := Zn_pos hgc hg0 hgb
  have hb : 0 ≤ b := le_trans (hg0 0) (hgb 0)
  have hD : 0 ≤ D := le_trans (abs_nonneg _) (hg'b 0)
  rw [abs_div, abs_of_pos hZ, div_le_div_iff₀ hZ (by norm_num)]
  have hcp := cosh_pos e
  have ht : |sinh e / cosh e| ≤ 1 := by
    rw [abs_div, abs_of_pos hcp, div_le_one hcp]
    have := cosh_sq e; nlinarith [abs_nonneg (sinh e), sq_abs (sinh e), cosh_pos e]
  have hs1 : |sinh e / cosh e ^ 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (pow_pos hcp 2), div_le_one (pow_pos hcp 2)]
    have h1 : 1 ≤ cosh e := Real.one_le_cosh e
    have : |sinh e| ≤ cosh e := by
      rw [abs_div, abs_of_pos hcp, div_le_one hcp] at ht; exact ht
    nlinarith
  have hA : |1 + g e| ≤ 1 + b := by
    rw [abs_le]; constructor <;> linarith [hg0 e, hgb e]
  have hsech : |1 / cosh e| ≤ 1 := by
    rw [abs_of_pos (one_div_pos.2 hcp), div_le_one hcp]; exact Real.one_le_cosh e
  have hB : |1 / cosh e * g' e| ≤ D := by
    rw [abs_mul]
    calc |1 / cosh e| * |g' e| ≤ 1 * D := mul_le_mul hsech (hg'b e) (abs_nonneg _) zero_le_one
      _ = D := one_mul D
  calc |-(sinh e / cosh e ^ 2) * (1 + g e) + 1 / cosh e * g' e| * 2
      ≤ (1 + b + D) * 2 := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        calc _ ≤ |-(sinh e / cosh e ^ 2) * (1 + g e)| + |1 / cosh e * g' e| := abs_add_le _ _
          _ ≤ 1 * (1 + b) + D := by
              rw [abs_mul, abs_neg]; gcongr
          _ = 1 + b + D := by ring
    _ ≤ (1 + b + D) * Zn g := by
        apply mul_le_mul_of_nonneg_left (Zn_ge hgc hg0 hgb) (by positivity)

/-! ## The comb packet -/

open ReputationExit.PB

/-- Comb profile `B(y) = max(cos 2πy, 0)²`, period 1, with `B(y) B(y + 1/2) = 0`. -/
def Bc (y : ℝ) : ℝ := psi (cos (2 * π * y))

/-- Its derivative. -/
def Bc' (y : ℝ) : ℝ := 2 * max (cos (2 * π * y)) 0 * (-sin (2 * π * y) * (2 * π))

/-- Envelope `env(x) = φ(4(x - 1/2))`, supported in `[1/4, 3/4]`. -/
def env (x : ℝ) : ℝ := phi (4 * (x - 1 / 2))

/-- Its derivative. -/
def env' (x : ℝ) : ℝ :=
  2 * max (1 - (4 * (x - 1 / 2)) ^ 2) 0 * (-(2 * (4 * (x - 1 / 2)))) * 4

/-- The comb packet `P_M(x) = env(x) B(M x)`. -/
def Pk (M x : ℝ) : ℝ := env x * Bc (M * x)

/-- Its derivative. -/
def Pk' (M x : ℝ) : ℝ := env' x * Bc (M * x) + env x * (Bc' (M * x) * M)

lemma Bc_hasDerivAt (y : ℝ) : HasDerivAt Bc (Bc' y) y := by
  unfold Bc Bc'
  have h1 : HasDerivAt (fun y => 2 * π * y) (2 * π) y := by
    simpa using (hasDerivAt_id y).const_mul (2 * π)
  have h2 := (h1.cos)
  exact (psi_hasDeriv _).comp y h2

lemma env_hasDerivAt (x : ℝ) : HasDerivAt env (env' x) x := by
  unfold env env'
  have h1 : HasDerivAt (fun x => 4 * (x - 1 / 2)) (4 * 1) x :=
    ((hasDerivAt_id x).sub_const (1 / 2)).const_mul 4
  rw [mul_one] at h1
  exact (phi_hasDeriv _).comp x h1

lemma Pk_hasDerivAt (M x : ℝ) : HasDerivAt (Pk M) (Pk' M x) x := by
  unfold Pk Pk'
  have h1 : HasDerivAt (fun x => M * x) M x := by
    simpa using (hasDerivAt_id x).const_mul M
  have h2 : HasDerivAt (fun x => Bc (M * x)) (Bc' (M * x) * M) x :=
    (Bc_hasDerivAt (M * x)).comp x h1
  exact (env_hasDerivAt x).mul h2

lemma Bc_nonneg (y : ℝ) : 0 ≤ Bc y := psi_nonneg _

lemma Bc_le_one (y : ℝ) : Bc y ≤ 1 := by
  unfold Bc psi
  have h0 : 0 ≤ max (cos (2 * π * y)) 0 := le_max_right _ _
  have h1 : max (cos (2 * π * y)) 0 ≤ 1 := max_le (cos_le_one _) zero_le_one
  nlinarith

lemma Bc_anti (y : ℝ) : Bc y * Bc (y + 1 / 2) = 0 := by
  unfold Bc
  have : cos (2 * π * (y + 1 / 2)) = -cos (2 * π * y) := by
    rw [show 2 * π * (y + 1 / 2) = 2 * π * y + π by ring, cos_add_pi]
  rw [this]
  rcases le_total (cos (2 * π * y)) 0 with h | h
  · rw [psi_of_nonpos h, zero_mul]
  · rw [psi_of_nonpos (show -cos (2 * π * y) ≤ 0 by linarith), mul_zero]

lemma Bc_periodic (y : ℝ) (m : ℤ) : Bc (y + m) = Bc y := by
  unfold Bc
  rw [show 2 * π * (y + m) = 2 * π * y + m * (2 * π) by ring, cos_add_int_mul_two_pi]

lemma Bc_cont : Continuous Bc := (Bc_hasDerivAt · |>.differentiableAt) |> fun h =>
  (Differentiable.continuous fun y => h y)

lemma Bc'_cont : Continuous Bc' := by
  unfold Bc'
  have hc : Continuous fun y : ℝ => cos (2 * π * y) := continuous_cos.comp (continuous_const.mul continuous_id)
  have hs : Continuous fun y : ℝ => sin (2 * π * y) := continuous_sin.comp (continuous_const.mul continuous_id)
  exact (continuous_const.mul (hc.max continuous_const)).mul (hs.neg.mul continuous_const)

lemma Bc'_bound (y : ℝ) : |Bc' y| ≤ 4 * π := by
  unfold Bc'
  have h0 : 0 ≤ max (cos (2 * π * y)) 0 := le_max_right _ _
  have h1 : max (cos (2 * π * y)) 0 ≤ 1 := max_le (cos_le_one _) zero_le_one
  have hs := abs_sin_le_one (2 * π * y)
  rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg h0, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
  calc |(2:ℝ)| * max (cos (2 * π * y)) 0 * (|sin (2 * π * y)| * (2 * π))
      ≤ 2 * 1 * (1 * (2 * π)) := by
        rw [abs_two]; gcongr
    _ = 4 * π := by ring

lemma env_nonneg (x : ℝ) : 0 ≤ env x := phi_nonneg _

lemma env_le_one (x : ℝ) : env x ≤ 1 := phi_le_one _

lemma env_cont : Continuous env := phi_cont.comp (continuous_const.mul (continuous_id.sub continuous_const))

lemma env'_cont : Continuous env' := by
  unfold env'
  have hv : Continuous fun x : ℝ => 4 * (x - 1 / 2) := continuous_const.mul (continuous_id.sub continuous_const)
  exact ((continuous_const.mul ((continuous_const.sub (hv.pow 2)).max continuous_const)).mul
    (continuous_const.mul hv).neg).mul continuous_const

lemma env'_bound (x : ℝ) : |env' x| ≤ 16 := by
  unfold env'
  set v := 4 * (x - 1 / 2)
  rcases le_total (1 - v ^ 2) 0 with h | h
  · rw [max_eq_right h]; simp
  · rw [max_eq_left h]
    have hv : |v| ≤ 1 := by
      have : v ^ 2 ≤ 1 := by linarith
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have h1 : 1 - v ^ 2 ≤ 1 := by nlinarith [sq_nonneg v]
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_nonneg h]
    calc |(2:ℝ)| * (1 - v ^ 2) * (|(2:ℝ)| * |v|) * |(4:ℝ)| ≤ 2 * 1 * (2 * 1) * 4 := by
          simp only [abs_two, show |(4:ℝ)| = 4 by norm_num]; gcongr
      _ = 16 := by norm_num

lemma env_zero_of {x : ℝ} (hx : x ∉ Ioo (1 / 4 : ℝ) (3 / 4)) : env x = 0 := by
  unfold env
  apply phi_zero_of
  simp only [mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hx | hx
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

lemma Pk_nonneg (M x : ℝ) : 0 ≤ Pk M x := mul_nonneg (env_nonneg x) (Bc_nonneg _)

lemma Pk_le_one (M x : ℝ) : Pk M x ≤ 1 := by
  unfold Pk
  have := env_nonneg x; have := env_le_one x; have := Bc_nonneg (M * x); have := Bc_le_one (M * x)
  nlinarith

lemma Pk_cont (M : ℝ) : Continuous (Pk M) :=
  env_cont.mul (Bc_cont.comp (continuous_const.mul continuous_id))

lemma Pk'_cont (M : ℝ) : Continuous (Pk' M) := by
  unfold Pk'
  exact (env'_cont.mul (Bc_cont.comp (continuous_const.mul continuous_id))).add
    (env_cont.mul ((Bc'_cont.comp (continuous_const.mul continuous_id)).mul continuous_const))

lemma Pk'_bound (M x : ℝ) : |Pk' M x| ≤ 16 + 4 * π * |M| := by
  unfold Pk'
  have h1 := env'_bound x
  have h2 := Bc_nonneg (M * x); have h3 := Bc_le_one (M * x)
  have h4 := env_nonneg x; have h5 := env_le_one x
  have h6 := Bc'_bound (M * x)
  calc |env' x * Bc (M * x) + env x * (Bc' (M * x) * M)|
      ≤ |env' x * Bc (M * x)| + |env x * (Bc' (M * x) * M)| := abs_add_le _ _
    _ = |env' x| * Bc (M * x) + env x * (|Bc' (M * x)| * |M|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h2, abs_of_nonneg h4]
    _ ≤ 16 * 1 + 1 * (4 * π * |M|) := by
        gcongr
    _ = 16 + 4 * π * |M| := by ring

lemma Pk_zero_of {M x : ℝ} (hx : x ∉ Ioo (1 / 4 : ℝ) (3 / 4)) : Pk M x = 0 := by
  unfold Pk; rw [env_zero_of hx, zero_mul]

/-! ## The comb noise -/

/-- Symmetric comb perturbation `g(e) = a (P_M(e) + P_M(-e))`. -/
def gc (a M : ℝ) (e : ℝ) : ℝ := a * (Pk M e + Pk M (-e))

/-- Its derivative. -/
def gc' (a M : ℝ) (e : ℝ) : ℝ := a * (Pk' M e - Pk' M (-e))

/-- The comb noise density `q(e) = sech(e)(1 + a(P_M(e) + P_M(-e)))/Z`. -/
def qcomb (a M : ℝ) : ℝ → ℝ := qn (gc a M)

/-- Its derivative. -/
def qcomb' (a M : ℝ) : ℝ → ℝ := qn' (gc a M) (gc' a M)

variable {a M : ℝ}

lemma gc_hasDerivAt (e : ℝ) : HasDerivAt (gc a M) (gc' a M e) e := by
  unfold gc gc'
  have h1 := Pk_hasDerivAt M e
  have h2 : HasDerivAt (fun e => Pk M (-e)) (Pk' M (-e) * (-1)) e :=
    (Pk_hasDerivAt M (-e)).comp e (hasDerivAt_neg e)
  exact ((h1.add h2).const_mul a).congr_deriv (by ring)

lemma gc_cont : Continuous (gc a M) := by
  unfold gc; exact continuous_const.mul ((Pk_cont M).add ((Pk_cont M).comp continuous_neg))

lemma gc'_cont : Continuous (gc' a M) := by
  unfold gc'; exact continuous_const.mul ((Pk'_cont M).sub ((Pk'_cont M).comp continuous_neg))

lemma gc_nonneg (ha : 0 ≤ a) (e : ℝ) : 0 ≤ gc a M e :=
  mul_nonneg ha (add_nonneg (Pk_nonneg M e) (Pk_nonneg M (-e)))

lemma gc_le (ha : 0 ≤ a) (e : ℝ) : gc a M e ≤ 2 * a := by
  unfold gc
  have := Pk_le_one M e; have := Pk_le_one M (-e)
  nlinarith

lemma gc_symm (e : ℝ) : gc a M (-e) = gc a M e := by
  unfold gc; rw [neg_neg, add_comm]

lemma gc'_bound (ha : 0 ≤ a) (e : ℝ) : |gc' a M e| ≤ 2 * a * (16 + 4 * π * |M|) := by
  unfold gc'
  rw [abs_mul, abs_of_nonneg ha]
  have h1 := Pk'_bound M e; have h2 := Pk'_bound M (-e)
  have : |Pk' M e - Pk' M (-e)| ≤ 2 * (16 + 4 * π * |M|) := by
    calc _ ≤ |Pk' M e| + |Pk' M (-e)| := abs_sub _ _
      _ ≤ _ := by linarith
  calc a * |Pk' M e - Pk' M (-e)| ≤ a * (2 * (16 + 4 * π * |M|)) := by gcongr
    _ = _ := by ring

lemma qcomb_lo (ha : 0 ≤ a) (e : ℝ) : 1 / (4 * (1 + 2 * a)) * exp (-|e|) ≤ qcomb a M e :=
  qn_lo gc_cont (gc_nonneg ha) (gc_le ha) e

lemma qcomb_hi (ha : 0 ≤ a) (e : ℝ) : qcomb a M e ≤ (1 + 2 * a) * exp (-|e|) :=
  qn_hi gc_cont (gc_nonneg ha) (gc_le ha) e

lemma qcomb_int (ha : 0 ≤ a) : Integrable (qcomb a M) := qn_int gc_cont (gc_nonneg ha) (gc_le ha)

lemma qcomb_one (ha : 0 ≤ a) : ∫ e, qcomb a M e = 1 := qn_one gc_cont (gc_nonneg ha) (gc_le ha)

lemma qcomb_symm (e : ℝ) : qcomb a M (-e) = qcomb a M e := qn_symm gc_symm e

lemma qcomb_hasDerivAt (e : ℝ) : HasDerivAt (qcomb a M) (qcomb' a M e) e :=
  qn_hasDerivAt gc_hasDerivAt e

lemma qcomb'_cont : Continuous (qcomb' a M) := qn'_cont gc_cont gc'_cont

lemma qcomb'_bound (ha : 0 ≤ a) (e : ℝ) :
    |qcomb' a M e| ≤ (1 + 2 * a + 2 * a * (16 + 4 * π * |M|)) / 2 :=
  qn'_bound gc_cont (gc_nonneg ha) (gc_le ha) (gc'_bound ha) e

end

end ReputationExit.CN


namespace ReputationExit.CN

open MeasureTheory Set Filter Topology Real

/-- Assumption 3 for the comb noise. -/
theorem a3_comb (a M : ℝ) (ha : 0 ≤ a)
    (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ) (p p' g : ℝ → ℝ) (S G0 ς : ℝ)
    (hς : 0 < ς) (hpd : ∀ t, HasDerivAt p (p' t) t) (hpos : ∀ t, 0 < p t)
    (hbdd : BddAbove (Set.range p)) (hpi : Integrable p) (hp1 : ∫ t, p t = 1)
    (hsym : ∀ x, p (mu + x) = p (mu - x)) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1)
    (hg : ∀ t, 0 ≤ g t) (hgi : Integrable g) (hG : ∫ t, g t ≤ G0)
    (hb : ∀ t, |p' t| ≤ (S + g t) * p t) (hS : 0 ≤ S)
    (hSς : S * ς ≤ 1 / (64 * (1 + 2 * a) ^ 2))
    (hG0 : G0 ≤ 1 / (768 * (1 + 2 * a) ^ 4)) :
    (⟨cmax, hcmax, kappa, mu, p, qcomb a M⟩ : RegimeGame).Assumption3 ς := by
  have h1a : 0 < 1 + 2 * a := by linarith
  have hc1 : 0 < 1 / (4 * (1 + 2 * a)) := by positivity
  have hρ : (1 + 2 * a) / (1 / (4 * (1 + 2 * a))) = 4 * (1 + 2 * a) ^ 2 := by
    field_simp
  refine ReputationExit.assumption_3_comparable_noise (qcomb a M) (qcomb' a M)
    ((1 + 2 * a + 2 * a * (16 + 4 * π * |M|)) / 2) (1 / (4 * (1 + 2 * a))) (1 + 2 * a)
    qcomb_hasDerivAt qcomb'_cont (qcomb'_bound ha) hc1 (qcomb_lo ha) (qcomb_hi ha) (qcomb_int ha)
    (qcomb_one ha) qcomb_symm cmax hcmax kappa mu p p' g S G0 ς hς hpd hpos hbdd hpi hp1 hsym hmu
    hg hgi hG hb hS ?_ ?_
  · rw [hρ]; convert hSς using 2; ring
  · rw [hρ]; convert hG0 using 2; ring

end ReputationExit.CN


/-!
# CN3: tail comb noise `q(e) ∝ sech(e) (1 + a (F(e) + F(-e)))`, `F = Σ_n env(x-2n) B(K e^{2n} x)`.
-/

namespace ReputationExit.CN

open MeasureTheory Set Filter Topology Real
open ReputationExit.CH ReputationExit.PB

noncomputable section

/-- Generic derivative bound with a `sech`-weighted bound on `g'`. -/
lemma qn'_bound2 {g g' : ℝ → ℝ} {b D : ℝ} (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e)
    (hgb : ∀ e, g e ≤ b) (hg'b : ∀ e, |1 / cosh e * g' e| ≤ D) (e : ℝ) :
    |qn' g g' e| ≤ (1 + b + D) / 2 := by
  unfold qn'
  have hZ := Zn_pos hgc hg0 hgb
  have hb : 0 ≤ b := le_trans (hg0 0) (hgb 0)
  have hD : 0 ≤ D := le_trans (abs_nonneg _) (hg'b 0)
  rw [abs_div, abs_of_pos hZ, div_le_div_iff₀ hZ (by norm_num)]
  have hcp := cosh_pos e
  have ht : |sinh e / cosh e| ≤ 1 := by
    rw [abs_div, abs_of_pos hcp, div_le_one hcp]
    have := cosh_sq e; nlinarith [abs_nonneg (sinh e), sq_abs (sinh e), cosh_pos e]
  have hs1 : |sinh e / cosh e ^ 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (pow_pos hcp 2), div_le_one (pow_pos hcp 2)]
    have h1 : 1 ≤ cosh e := Real.one_le_cosh e
    have : |sinh e| ≤ cosh e := by
      rw [abs_div, abs_of_pos hcp, div_le_one hcp] at ht; exact ht
    nlinarith
  have hA : |1 + g e| ≤ 1 + b := by
    rw [abs_le]; constructor <;> linarith [hg0 e, hgb e]
  calc |-(sinh e / cosh e ^ 2) * (1 + g e) + 1 / cosh e * g' e| * 2
      ≤ (1 + b + D) * 2 := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        calc _ ≤ |-(sinh e / cosh e ^ 2) * (1 + g e)| + |1 / cosh e * g' e| := abs_add_le _ _
          _ ≤ 1 * (1 + b) + D := by
              rw [abs_mul, abs_neg]; gcongr; exact hg'b e
          _ = 1 + b + D := by ring
    _ ≤ (1 + b + D) * Zn g := by
        apply mul_le_mul_of_nonneg_left (Zn_ge hgc hg0 hgb) (by positivity)

/-! ## Tail packets -/

/-- Frequency of packet `n`. -/
def Mf (K : ℝ) (n : ℕ) : ℝ := K * exp (2 * n)

/-- Packet `n`: envelope on `(2n + 1/4, 2n + 3/4)`, comb of frequency `K e^{2n}`. -/
def tp (K : ℝ) (n : ℕ) (x : ℝ) : ℝ := Pk (Mf K n) (x - 2 * n)

/-- Its derivative. -/
def tp' (K : ℝ) (n : ℕ) (x : ℝ) : ℝ := Pk' (Mf K n) (x - 2 * n)

/-- Sum of the packets. -/
def FF (K : ℝ) (x : ℝ) : ℝ := ∑' n : ℕ, tp K n x

/-- Its derivative. -/
def FF' (K : ℝ) (x : ℝ) : ℝ := ∑' n : ℕ, tp' K n x

/-- Index of the packet near `x`. -/
def nidx (x : ℝ) : ℕ := ⌊x / 2⌋₊

lemma env'_zero_of {x : ℝ} (hx : x ∉ Ioo (1 / 4 : ℝ) (3 / 4)) : env' x = 0 := by
  unfold env'
  have : 1 - (4 * (x - 1 / 2)) ^ 2 ≤ 0 := by
    simp only [mem_Ioo, not_and_or, not_lt] at hx
    rcases hx with hx | hx <;> nlinarith
  rw [max_eq_right this]; ring

lemma Pk'_zero_of {M x : ℝ} (hx : x ∉ Ioo (1 / 4 : ℝ) (3 / 4)) : Pk' M x = 0 := by
  unfold Pk'; rw [env'_zero_of hx, env_zero_of hx]; ring

lemma off_support {x y : ℝ} (hy : |y - x| < 1 / 4) {n : ℕ} (hn : n ≠ nidx x) :
    y - 2 * n ∉ Ioo (1 / 4 : ℝ) (3 / 4) := by
  have hy' := abs_lt.1 hy
  rcases lt_or_gt_of_ne hn with h | h
  · -- `n < nidx x`
    have hm1 : 1 ≤ nidx x := by omega
    have hx0 : 0 ≤ x / 2 := by
      by_contra hneg
      have : nidx x = 0 := Nat.floor_eq_zero.2 (by linarith)
      omega
    have hle : (nidx x : ℝ) ≤ x / 2 := Nat.floor_le hx0
    have hn1 : (n : ℝ) + 1 ≤ nidx x := by exact_mod_cast h
    intro hmem
    have := hmem.2
    linarith
  · -- `nidx x < n`
    have hlt : x / 2 < (nidx x : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn1 : (nidx x : ℝ) + 1 ≤ n := by exact_mod_cast h
    intro hmem
    have := hmem.1
    linarith

lemma tp_zero {x y : ℝ} (hy : |y - x| < 1 / 4) (K : ℝ) {n : ℕ} (hn : n ≠ nidx x) : tp K n y = 0 :=
  Pk_zero_of (off_support hy hn)

lemma tp'_zero {x y : ℝ} (hy : |y - x| < 1 / 4) (K : ℝ) {n : ℕ} (hn : n ≠ nidx x) : tp' K n y = 0 :=
  Pk'_zero_of (off_support hy hn)

lemma FF_eq {x y : ℝ} (hy : |y - x| < 1 / 4) (K : ℝ) : FF K y = tp K (nidx x) y := by
  unfold FF
  exact tsum_eq_single _ fun n hn => tp_zero hy K hn

lemma FF'_eq {x y : ℝ} (hy : |y - x| < 1 / 4) (K : ℝ) : FF' K y = tp' K (nidx x) y := by
  unfold FF'
  exact tsum_eq_single _ fun n hn => tp'_zero hy K hn

lemma tp_hasDerivAt (K : ℝ) (n : ℕ) (x : ℝ) : HasDerivAt (tp K n) (tp' K n x) x := by
  unfold tp tp'
  have h : HasDerivAt (fun x : ℝ => x - 2 * n) 1 x := (hasDerivAt_id x).sub_const _
  have := (Pk_hasDerivAt (Mf K n) (x - 2 * n)).comp x h
  rw [mul_one] at this; exact this

lemma near (x : ℝ) : ∀ᶠ y in 𝓝 x, |y - x| < 1 / 4 := by
  have : Metric.ball x (1 / 4) ∈ 𝓝 x := Metric.ball_mem_nhds x (by norm_num)
  filter_upwards [this] with y hy
  rwa [Metric.mem_ball, Real.dist_eq] at hy

lemma FF_hasDerivAt (K x : ℝ) : HasDerivAt (FF K) (FF' K x) x := by
  have h1 : FF K =ᶠ[𝓝 x] tp K (nidx x) := by
    filter_upwards [near x] with y hy using FF_eq hy K
  rw [FF'_eq (x := x) (by simp) K]
  exact (tp_hasDerivAt K (nidx x) x).congr_of_eventuallyEq h1

lemma FF'_contAt (K x : ℝ) : ContinuousAt (FF' K) x := by
  have h1 : FF' K =ᶠ[𝓝 x] tp' K (nidx x) := by
    filter_upwards [near x] with y hy using FF'_eq hy K
  refine ContinuousAt.congr ?_ h1.symm
  unfold tp'
  exact ((Pk'_cont _).comp (continuous_id.sub continuous_const)).continuousAt

lemma FF'_cont (K : ℝ) : Continuous (FF' K) := continuous_iff_continuousAt.2 (FF'_contAt K)

lemma FF_cont (K : ℝ) : Continuous (FF K) :=
  continuous_iff_continuousAt.2 fun x => (FF_hasDerivAt K x).continuousAt

lemma FF_nonneg (K x : ℝ) : 0 ≤ FF K x := by
  rw [FF_eq (x := x) (by simp) K]; exact Pk_nonneg _ _

lemma FF_le_one (K x : ℝ) : FF K x ≤ 1 := by
  rw [FF_eq (x := x) (by simp) K]; exact Pk_le_one _ _

/-- The weighted derivative bound `sech(x) |F'(x)| ≤ 32 + 8πK`. -/
lemma sech_FF'_le {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : |1 / cosh x * FF' K x| ≤ 32 + 8 * π * K := by
  rw [FF'_eq (x := x) (by simp) K]
  set n := nidx x
  by_cases hs : x - 2 * n ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  · have hxn : 2 * (n : ℝ) ≤ |x| := by
      rw [abs_of_pos (by linarith [hs.1, (Nat.cast_nonneg n : (0:ℝ) ≤ n)])]; linarith [hs.1]
    have h1 : 1 / cosh x ≤ 2 * exp (-(2 * n)) :=
      (sech_le x).trans (by gcongr)
    have h2 : |tp' K n x| ≤ 16 + 4 * π * |Mf K n| := Pk'_bound _ _
    have hM : |Mf K n| = K * exp (2 * n) := by
      unfold Mf; rw [abs_of_nonneg (by positivity)]
    rw [hM] at h2
    rw [abs_mul, abs_of_pos (one_div_pos.2 (cosh_pos x))]
    have he : exp (-(2 * (n : ℝ))) * exp (2 * n) = 1 := by rw [← exp_add]; simp
    have he1 : exp (-(2 * (n : ℝ))) ≤ 1 := exp_le_one_iff.2 (by
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    calc 1 / cosh x * |tp' K n x| ≤ 2 * exp (-(2 * n)) * (16 + 4 * π * (K * exp (2 * n))) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 32 * exp (-(2 * n)) + 8 * π * K * (exp (-(2 * (n : ℝ))) * exp (2 * n)) := by ring
      _ ≤ 32 + 8 * π * K := by
          rw [he]; nlinarith [pi_pos]
  · unfold tp'; rw [Pk'_zero_of hs]; simp; positivity

/-! ## The tail comb noise -/

/-- `g(e) = a (F(e) + F(-e))`. -/
def gt (a K : ℝ) (e : ℝ) : ℝ := a * (FF K e + FF K (-e))

/-- Its derivative. -/
def gt' (a K : ℝ) (e : ℝ) : ℝ := a * (FF' K e - FF' K (-e))

/-- The tail comb noise density. -/
def qtail (a K : ℝ) : ℝ → ℝ := qn (gt a K)

/-- Its derivative. -/
def qtail' (a K : ℝ) : ℝ → ℝ := qn' (gt a K) (gt' a K)

variable {a K : ℝ}

lemma gt_hasDerivAt (e : ℝ) : HasDerivAt (gt a K) (gt' a K e) e := by
  unfold gt gt'
  have h1 := FF_hasDerivAt K e
  have h2 : HasDerivAt (fun e => FF K (-e)) (FF' K (-e) * (-1)) e :=
    (FF_hasDerivAt K (-e)).comp e (hasDerivAt_neg e)
  exact ((h1.add h2).const_mul a).congr_deriv (by ring)

lemma gt_cont : Continuous (gt a K) := by
  unfold gt; exact continuous_const.mul ((FF_cont K).add ((FF_cont K).comp continuous_neg))

lemma gt'_cont : Continuous (gt' a K) := by
  unfold gt'; exact continuous_const.mul ((FF'_cont K).sub ((FF'_cont K).comp continuous_neg))

lemma gt_nonneg (ha : 0 ≤ a) (e : ℝ) : 0 ≤ gt a K e :=
  mul_nonneg ha (add_nonneg (FF_nonneg K e) (FF_nonneg K (-e)))

lemma gt_le (ha : 0 ≤ a) (e : ℝ) : gt a K e ≤ 2 * a := by
  unfold gt
  have := FF_le_one K e; have := FF_le_one K (-e)
  nlinarith

lemma gt_symm (e : ℝ) : gt a K (-e) = gt a K e := by
  unfold gt; rw [neg_neg, add_comm]

lemma gt'_bound (ha : 0 ≤ a) (hK : 0 ≤ K) (e : ℝ) :
    |1 / cosh e * gt' a K e| ≤ 2 * a * (32 + 8 * π * K) := by
  unfold gt'
  have h1 := sech_FF'_le hK e
  have h2 := sech_FF'_le hK (-e)
  rw [cosh_neg] at h2
  rw [show 1 / cosh e * (a * (FF' K e - FF' K (-e))) =
    a * (1 / cosh e * FF' K e - 1 / cosh e * FF' K (-e)) by ring, abs_mul, abs_of_nonneg ha]
  have : |1 / cosh e * FF' K e - 1 / cosh e * FF' K (-e)| ≤ 2 * (32 + 8 * π * K) := by
    calc _ ≤ |1 / cosh e * FF' K e| + |1 / cosh e * FF' K (-e)| := abs_sub _ _
      _ ≤ _ := by linarith
  calc a * |1 / cosh e * FF' K e - 1 / cosh e * FF' K (-e)| ≤ a * (2 * (32 + 8 * π * K)) := by
        gcongr
    _ = _ := by ring

lemma qtail_lo (ha : 0 ≤ a) (e : ℝ) : 1 / (4 * (1 + 2 * a)) * exp (-|e|) ≤ qtail a K e :=
  qn_lo gt_cont (gt_nonneg ha) (gt_le ha) e

lemma qtail_hi (ha : 0 ≤ a) (e : ℝ) : qtail a K e ≤ (1 + 2 * a) * exp (-|e|) :=
  qn_hi gt_cont (gt_nonneg ha) (gt_le ha) e

lemma qtail_int (ha : 0 ≤ a) : Integrable (qtail a K) := qn_int gt_cont (gt_nonneg ha) (gt_le ha)

lemma qtail_one (ha : 0 ≤ a) : ∫ e, qtail a K e = 1 := qn_one gt_cont (gt_nonneg ha) (gt_le ha)

lemma qtail_symm (e : ℝ) : qtail a K (-e) = qtail a K e := qn_symm gt_symm e

lemma qtail_hasDerivAt (e : ℝ) : HasDerivAt (qtail a K) (qtail' a K e) e :=
  qn_hasDerivAt gt_hasDerivAt e

lemma qtail'_cont : Continuous (qtail' a K) := qn'_cont gt_cont gt'_cont

lemma qtail'_bound (ha : 0 ≤ a) (hK : 0 ≤ K) (e : ℝ) :
    |qtail' a K e| ≤ (1 + 2 * a + 2 * a * (32 + 8 * π * K)) / 2 :=
  qn'_bound2 gt_cont (gt_nonneg ha) (gt_le ha) (gt'_bound ha hK) e

/-- Assumption 3 for the tail comb noise. -/
theorem a3_tail (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ) (p p' g : ℝ → ℝ) (S G0 ς : ℝ)
    (hς : 0 < ς) (hpd : ∀ t, HasDerivAt p (p' t) t) (hpos : ∀ t, 0 < p t)
    (hbdd : BddAbove (Set.range p)) (hpi : Integrable p) (hp1 : ∫ t, p t = 1)
    (hsym : ∀ x, p (mu + x) = p (mu - x)) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1)
    (hg : ∀ t, 0 ≤ g t) (hgi : Integrable g) (hG : ∫ t, g t ≤ G0)
    (hb : ∀ t, |p' t| ≤ (S + g t) * p t) (hS : 0 ≤ S)
    (hSς : S * ς ≤ 1 / (64 * (1 + 2 * a) ^ 2))
    (hG0 : G0 ≤ 1 / (768 * (1 + 2 * a) ^ 4)) :
    (⟨cmax, hcmax, kappa, mu, p, qtail a K⟩ : RegimeGame).Assumption3 ς := by
  have h1a : 0 < 1 + 2 * a := by linarith
  have hc1 : 0 < 1 / (4 * (1 + 2 * a)) := by positivity
  have hρ : (1 + 2 * a) / (1 / (4 * (1 + 2 * a))) = 4 * (1 + 2 * a) ^ 2 := by
    field_simp
  refine ReputationExit.assumption_3_comparable_noise (qtail a K) (qtail' a K)
    ((1 + 2 * a + 2 * a * (32 + 8 * π * K)) / 2) (1 / (4 * (1 + 2 * a))) (1 + 2 * a)
    qtail_hasDerivAt qtail'_cont (qtail'_bound ha hK) hc1 (qtail_lo ha) (qtail_hi ha)
    (qtail_int ha) (qtail_one ha) qtail_symm cmax hcmax kappa mu p p' g S G0 ς hς hpd hpos hbdd
    hpi hp1 hsym hmu hg hgi hG hb hS ?_ ?_
  · rw [hρ]; convert hSς using 2; ring
  · rw [hρ]; convert hG0 using 2; ring

end

end ReputationExit.CN


/-!
# PW1: comb wiggles of the prior accumulating at `θs`.

`W θ = Σ_k A ς_k tp K (k+1) ((θs - θ)/ς_k)`: the `k`-th wiggle copies the `(k+1)`-st noise packet
at scale `ς_k`, located at `θs - θ ∈ ς_k (2k+2+1/4, 2k+2+3/4)`.
-/

namespace ReputationExit.CW

open MeasureTheory Set Filter Topology Real Asymptotics
open ReputationExit.CN ReputationExit.PB

noncomputable section

variable (A K θs : ℝ) (ς : ℕ → ℝ)

/-- The `k`-th wiggle. -/
def Wk (k : ℕ) (θ : ℝ) : ℝ := A * ς k * tp K (k + 1) ((θs - θ) / ς k)

/-- Its derivative. -/
def Wk' (k : ℕ) (θ : ℝ) : ℝ := -(A * tp' K (k + 1) ((θs - θ) / ς k))

/-- The wiggle sum. -/
def WW (θ : ℝ) : ℝ := ∑' k, Wk A K θs ς k θ

/-- Its derivative. -/
def WW' (θ : ℝ) : ℝ := ∑' k, Wk' A K θs ς k θ

/-- The dominating function for `|W'|`. -/
def gW (θ : ℝ) : ℝ := ∑' k, |Wk' A K θs ς k θ|

/-- `θ` lies in the active window of wiggle `k`. -/
def Act (k : ℕ) (θ : ℝ) : Prop := ς k * (2 * k + 2) < θs - θ ∧ θs - θ < ς k * (2 * k + 3)

variable {A K θs ς}

section basic

variable (hς : ∀ k, 0 < ς k) (hsep : ∀ k, ς (k + 1) * (2 * k + 5) ≤ ς k)
include hς

lemma act_of_tp {k : ℕ} {θ : ℝ} (h : (θs - θ) / ς k - 2 * ((k + 1 : ℕ) : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    Act θs ς k θ := by
  have hk := hς k
  obtain ⟨h1, h2⟩ := h
  push_cast at h1 h2
  constructor
  · have : 2 * (k : ℝ) + 2 < (θs - θ) / ς k := by linarith
    rwa [lt_div_iff₀ hk, mul_comm] at this
  · have : (θs - θ) / ς k < 2 * (k : ℝ) + 3 := by linarith
    rwa [div_lt_iff₀ hk, mul_comm] at this

lemma Wk_zero {k : ℕ} {θ : ℝ} (h : ¬ Act θs ς k θ) : Wk A K θs ς k θ = 0 := by
  unfold Wk tp
  rw [Pk_zero_of (fun hm => h (act_of_tp hς hm))]; ring

lemma Wk'_zero {k : ℕ} {θ : ℝ} (h : ¬ Act θs ς k θ) : Wk' A K θs ς k θ = 0 := by
  unfold Wk' tp'
  rw [Pk'_zero_of (fun hm => h (act_of_tp hς hm))]; ring

include hsep

/-- `r_k = ς_k (2k+3)` decreases by a factor `3`. -/
lemma r_succ (k : ℕ) : ς (k + 1) * (2 * ((k + 1 : ℕ) : ℝ) + 3) ≤ ς k * (2 * k + 3) / 3 := by
  have h := hsep k
  have hk := hς k
  push_cast
  have : ς (k + 1) * (2 * ((k : ℝ) + 1) + 3) = ς (k + 1) * (2 * k + 5) := by ring
  rw [this]
  have : ς k ≤ ς k * (2 * k + 3) / 3 := by
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  linarith

lemma r_anti {j k : ℕ} (h : j ≤ k) : ς k * (2 * k + 3) ≤ ς j * (2 * j + 3) := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    have := r_succ hς hsep m
    have hp : 0 ≤ ς m * (2 * (m : ℝ) + 3) := mul_nonneg (hς m).le (by positivity)
    push_cast at this ⊢
    linarith

lemma r_le (k : ℕ) : ς k * (2 * k + 3) ≤ ς 0 * 3 / 3 ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have := r_succ hς hsep n
    rw [pow_succ]
    calc ς (n + 1) * (2 * ((n + 1 : ℕ) : ℝ) + 3) ≤ ς n * (2 * n + 3) / 3 := this
      _ ≤ ς 0 * 3 / 3 ^ n / 3 := by gcongr
      _ = ς 0 * 3 / (3 ^ n * 3) := by ring

/-- Lower end of window `j` dominates the upper end of later windows. -/
lemma low_ge {j k : ℕ} (h : j < k) : ς k * (2 * k + 3) ≤ ς j * (2 * j + 2) := by
  have h1 := r_anti hς hsep (Nat.succ_le_of_lt h)
  have h2 := hsep j
  have hj := hς j
  push_cast at h1
  have : ς (j + 1) * (2 * ((j : ℝ) + 1) + 3) = ς (j + 1) * (2 * j + 5) := by ring
  rw [this] at h1
  have : ς j ≤ ς j * (2 * j + 2) := by
    have : (0:ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  linarith

lemma act_unique {j k : ℕ} {θ : ℝ} (hj : Act θs ς j θ) (hk : Act θs ς k θ) : j = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := low_ge hς hsep h; linarith [hj.1, hk.2]
  · have := low_ge hς hsep h; linarith [hj.2, hk.1]

lemma WW_eq {k : ℕ} {θ : ℝ} (hk : Act θs ς k θ) : WW A K θs ς θ = Wk A K θs ς k θ := by
  unfold WW
  exact tsum_eq_single k fun j hj => Wk_zero hς (fun ha => hj (act_unique hς hsep ha hk))

lemma WW_zero {θ : ℝ} (h : ∀ k, ¬ Act θs ς k θ) : WW A K θs ς θ = 0 := by
  unfold WW; simp [Wk_zero hς (h _)]

lemma WW'_eq {k : ℕ} {θ : ℝ} (hk : Act θs ς k θ) : WW' A K θs ς θ = Wk' A K θs ς k θ := by
  unfold WW'
  exact tsum_eq_single k fun j hj => Wk'_zero hς (fun ha => hj (act_unique hς hsep ha hk))

lemma WW'_zero {θ : ℝ} (h : ∀ k, ¬ Act θs ς k θ) : WW' A K θs ς θ = 0 := by
  unfold WW'; simp [Wk'_zero hς (h _)]

omit hsep in
lemma Wk_hasDerivAt (k : ℕ) (θ : ℝ) : HasDerivAt (Wk A K θs ς k) (Wk' A K θs ς k θ) θ := by
  unfold Wk Wk'
  have hk := (hς k).ne'
  have h1 : HasDerivAt (fun θ => (θs - θ) / ς k) (-1 / ς k) θ := by
    have := ((hasDerivAt_id θ).const_sub θs).div_const (ς k)
    simpa [neg_div] using this
  have h2 := ((tp_hasDerivAt K (k + 1) ((θs - θ) / ς k)).comp θ h1).const_mul (A * ς k)
  refine h2.congr_deriv ?_
  field_simp

omit hsep in
lemma Wk_nonneg (hA : 0 ≤ A) (k : ℕ) (θ : ℝ) : 0 ≤ Wk A K θs ς k θ := by
  unfold Wk tp; exact mul_nonneg (mul_nonneg hA (hς k).le) (Pk_nonneg _ _)

omit hsep in
lemma Wk_le (hA : 0 ≤ A) (k : ℕ) (θ : ℝ) : Wk A K θs ς k θ ≤ A * ς k := by
  unfold Wk tp
  have := Pk_le_one (Mf K (k + 1)) ((θs - θ) / ς k - 2 * ((k + 1 : ℕ) : ℝ))
  have h0 : 0 ≤ A * ς k := mul_nonneg hA (hς k).le
  nlinarith

omit hsep in
lemma Wk'_bound (hA : 0 ≤ A) (hK : 0 ≤ K) (k : ℕ) (θ : ℝ) :
    |Wk' A K θs ς k θ| ≤ A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) := by
  unfold Wk' tp'
  rw [abs_neg, abs_mul, abs_of_nonneg hA]
  have h := Pk'_bound (Mf K (k + 1)) ((θs - θ) / ς k - 2 * ((k + 1 : ℕ) : ℝ))
  have hM : |Mf K (k + 1)| = K * exp (2 * ((k + 1 : ℕ) : ℝ)) := by
    unfold Mf; rw [abs_of_nonneg (by positivity)]
  rw [hM] at h
  exact mul_le_mul_of_nonneg_left h hA

omit hς hsep in
lemma Wk'_cont (k : ℕ) : Continuous (Wk' A K θs ς k) := by
  unfold Wk' tp'
  exact (continuous_const.mul ((Pk'_cont _).comp
    (((continuous_const.sub continuous_id).div_const _).sub continuous_const))).neg

omit hsep in
lemma Wk_cont (k : ℕ) : Continuous (Wk A K θs ς k) :=
  continuous_iff_continuousAt.2 fun θ => (Wk_hasDerivAt hς k θ).continuousAt

lemma ς_le (k : ℕ) : ς k ≤ ς 0 := by
  induction k with
  | zero => exact le_rfl
  | succ n ih =>
    have h := hsep n
    have := hς (n + 1)
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

lemma WW_nonneg (hA : 0 ≤ A) (θ : ℝ) : 0 ≤ WW A K θs ς θ := by
  by_cases h : ∃ k, Act θs ς k θ
  · obtain ⟨k, hk⟩ := h; rw [WW_eq hς hsep hk]; exact Wk_nonneg hς hA k θ
  · push_neg at h; rw [WW_zero hς hsep h]

lemma WW_le (hA : 0 ≤ A) (θ : ℝ) : WW A K θs ς θ ≤ A * ς 0 := by
  have h0 : 0 ≤ A * ς 0 := mul_nonneg hA (hς 0).le
  by_cases h : ∃ k, Act θs ς k θ
  · obtain ⟨k, hk⟩ := h; rw [WW_eq hς hsep hk]
    refine (Wk_le hς hA k θ).trans (mul_le_mul_of_nonneg_left ?_ hA)
    exact ς_le hς hsep k
  · push_neg at h; rw [WW_zero hς hsep h]; exact h0

lemma exists_N {d : ℝ} (hd : 0 < d) : ∃ N : ℕ, ∀ k, N ≤ k → ς k * (2 * k + 3) < d := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < d / (ς 0 * 3 + 1) by
    have := hς 0; positivity) (show (1 / 3 : ℝ) < 1 by norm_num)
  refine ⟨N, fun k hk => ?_⟩
  have h1 := r_anti hς hsep hk
  have h2 := r_le hς hsep N
  have h3 : ς 0 * 3 / 3 ^ N = ς 0 * 3 * (1 / 3) ^ N := by rw [one_div_pow]; ring
  have h0 := hς 0
  rw [lt_div_iff₀ (by positivity)] at hN
  have h4 : ς 0 * 3 * (1 / 3) ^ N < d := by
    have hp : 0 ≤ (1 / 3 : ℝ) ^ N := by positivity
    nlinarith
  linarith

lemma WW_local {θ : ℝ} (hθ : θ < θs) : ∃ N : ℕ, ∀ y, |y - θ| < (θs - θ) / 2 →
    WW A K θs ς y = ∑ k ∈ Finset.range N, Wk A K θs ς k y ∧
    WW' A K θs ς y = ∑ k ∈ Finset.range N, Wk' A K θs ς k y := by
  obtain ⟨N, hN⟩ := exists_N hς hsep (show 0 < (θs - θ) / 2 by linarith)
  refine ⟨N, fun y hy => ?_⟩
  have hy' := abs_lt.1 hy
  have hna : ∀ k ∉ Finset.range N, ¬ Act θs ς k y := by
    intro k hk ha
    have := hN k (by simpa using hk)
    linarith [ha.2]
  exact ⟨tsum_eq_sum fun k hk => Wk_zero hς (hna k hk),
    tsum_eq_sum fun k hk => Wk'_zero hς (hna k hk)⟩

lemma WW_hasDerivAt (hA : 0 ≤ A) (θ : ℝ) : HasDerivAt (WW A K θs ς) (WW' A K θs ς θ) θ := by
  rcases lt_trichotomy θ θs with hθ | hθ | hθ
  · obtain ⟨N, hN⟩ := WW_local hς hsep hθ
    have hball : ∀ᶠ y in 𝓝 θ, |y - θ| < (θs - θ) / 2 := by
      have : Metric.ball θ ((θs - θ) / 2) ∈ 𝓝 θ := Metric.ball_mem_nhds θ (by linarith)
      filter_upwards [this] with y hy
      rwa [Metric.mem_ball, Real.dist_eq] at hy
    have heq : WW A K θs ς =ᶠ[𝓝 θ] fun y => ∑ k ∈ Finset.range N, Wk A K θs ς k y := by
      filter_upwards [hball] with y hy using (hN y hy).1
    rw [(hN θ (by simp; linarith)).2]
    have hs : HasDerivAt (fun y => ∑ k ∈ Finset.range N, Wk A K θs ς k y)
        (∑ k ∈ Finset.range N, Wk' A K θs ς k θ) θ :=
      HasDerivAt.fun_sum fun k _ => Wk_hasDerivAt hς k θ
    exact hs.congr_of_eventuallyEq heq
  · -- the accumulation point
    subst hθ
    have hW0 : WW A K θ ς θ = 0 := WW_zero hς hsep fun k ha => by
      have := ha.1; have := hς k
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have hW'0 : WW' A K θ ς θ = 0 := WW'_zero hς hsep fun k ha => by
      have := ha.1; have := hς k
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    rw [hW'0, hasDerivAt_iff_isLittleO, hW0]
    simp only [sub_zero, smul_zero]
    rw [isLittleO_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (A / ε)
    have hδ : 0 < ς N * (2 * N + 2) := mul_pos (hς N) (by positivity)
    have : Metric.ball θ (ς N * (2 * N + 2)) ∈ 𝓝 θ := Metric.ball_mem_nhds θ hδ
    filter_upwards [this] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (WW_nonneg hς hsep hA y)]
    by_cases h : ∃ k, Act θ ς k y
    · obtain ⟨k, hk⟩ := h
      rw [WW_eq hς hsep hk]
      have hkN : N ≤ k := by
        by_contra hlt
        push_neg at hlt
        have h1 := low_ge hς hsep hlt
        have h2 : ς N * (2 * N + 2) ≤ ς N * (2 * N + 3) := by nlinarith [hς N]
        have h3 := abs_lt.1 hy
        linarith [hk.1]
      have hd : ς k * (2 * k + 2) < |y - θ| := by
        rw [abs_sub_comm, abs_of_pos (by linarith [hk.1, mul_pos (hς k) (by positivity : (0:ℝ) < 2 * k + 2)])]
        exact hk.1
      have hkk : (N : ℝ) ≤ k := by exact_mod_cast hkN
      have hε' : A ≤ ε * (2 * k + 2) := by
        rw [div_lt_iff₀ hε] at hN; nlinarith
      calc Wk A K θ ς k y ≤ A * ς k := Wk_le hς hA k y
        _ ≤ ε * (2 * k + 2) * ς k := mul_le_mul_of_nonneg_right hε' (hς k).le
        _ = ε * (ς k * (2 * k + 2)) := by ring
        _ ≤ ε * |y - θ| := mul_le_mul_of_nonneg_left hd.le hε.le
    · push_neg at h; rw [WW_zero hς hsep h]; positivity
  · -- right of the accumulation point: everything vanishes
    have hna : ∀ y, θs < y → ∀ k, ¬ Act θs ς k y := fun y hy k ha => by
      have := ha.1; have := hς k
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have heq : WW A K θs ς =ᶠ[𝓝 θ] fun _ => 0 := by
      filter_upwards [lt_mem_nhds hθ] with y hy using WW_zero hς hsep (hna y hy)
    rw [WW'_zero hς hsep (hna θ hθ)]
    exact (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq heq

omit hsep in
lemma Wk'_le_ind (hA : 0 ≤ A) (hK : 0 ≤ K) (k : ℕ) (θ : ℝ) :
    |Wk' A K θs ς k θ| ≤ (Ioo (θs - ς k * (2 * k + 3)) (θs - ς k * (2 * k + 2))).indicator
      (fun _ => A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ))))) θ := by
  by_cases h : Act θs ς k θ
  · rw [indicator_of_mem (by constructor <;> linarith [h.1, h.2])]
    exact Wk'_bound hς hA hK k θ
  · rw [Wk'_zero hς h, abs_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _

omit hsep in
lemma Wk'_int (hA : 0 ≤ A) (hK : 0 ≤ K) (k : ℕ) :
    Integrable (fun θ => |Wk' A K θs ς k θ|) ∧
      ∫ θ, |Wk' A K θs ς k θ| ≤ A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) * ς k := by
  set C := A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ))))
  set I := Ioo (θs - ς k * (2 * k + 3)) (θs - ς k * (2 * k + 2))
  have hI : Integrable (I.indicator fun _ => C) :=
    (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp [I]))
  have hi : Integrable (fun θ => |Wk' A K θs ς k θ|) :=
    hI.mono' (Wk'_cont k).abs.aestronglyMeasurable (Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_abs]; exact Wk'_le_ind hς hA hK k θ)
  refine ⟨hi, ?_⟩
  calc ∫ θ, |Wk' A K θs ς k θ| ≤ ∫ θ, I.indicator (fun _ => C) θ :=
        integral_mono hi hI (fun θ => Wk'_le_ind hς hA hK k θ)
    _ = C * ς k := by
        rw [integral_indicator measurableSet_Ioo, setIntegral_const]
        have hk := hς k
        rw [Real.volume_real_Ioo_of_le (by nlinarith), smul_eq_mul]
        ring

omit hς hsep in
/-- Integrability of a nonnegative series of integrable functions. -/
lemma int_tsum_nonneg {f : ℕ → ℝ → ℝ} (hf0 : ∀ k x, 0 ≤ f k x) (hfi : ∀ k, Integrable (f k))
    (hs : ∀ x, Summable (fun k => f k x)) (hsum : Summable (fun k => ∫ x, f k x)) :
    Integrable (fun x => ∑' k, f k x) ∧ ∫ x, ∑' k, f k x = ∑' k, ∫ x, f k x := by
  have hsum' : Summable (fun k => ∫ x, ‖f k x‖) := by
    refine hsum.congr fun k => ?_
    congr 1; funext x; rw [Real.norm_eq_abs, abs_of_nonneg (hf0 k x)]
  refine ⟨?_, (integral_tsum_of_summable_integral_norm hfi hsum').symm⟩
  have hmeas : AEStronglyMeasurable (fun x => ∑' k, f k x) volume := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun n x => ∑ k ∈ Finset.range n, f k x) (fun n => ?_) ?_
    · exact (Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hfi k).aestronglyMeasurable)
    · exact Eventually.of_forall fun x => (hs x).hasSum.tendsto_sum_nat
  refine ⟨hmeas, ?_⟩
  unfold HasFiniteIntegral
  have h1 : ∀ x, ‖∑' k, f k x‖ₑ = ∑' k, ENNReal.ofReal (f k x) := by
    intro x
    rw [Real.enorm_eq_ofReal (tsum_nonneg (hf0 · x)), ENNReal.ofReal_tsum_of_nonneg (hf0 · x) (hs x)]
  simp_rw [h1]
  rw [lintegral_tsum (fun k => (hfi k).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
  have h2 : ∀ k, ∫⁻ x, ENNReal.ofReal (f k x) = ENNReal.ofReal (∫ x, f k x) := fun k =>
    (ofReal_integral_eq_lintegral_ofReal (hfi k) (Eventually.of_forall (hf0 k))).symm
  simp_rw [h2]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg (hf0 k)) hsum]
  exact ENNReal.ofReal_lt_top

lemma gW_props (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hsum : Summable (fun k : ℕ => A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) * ς k)) :
    Integrable (gW A K θs ς) ∧
      ∫ θ, gW A K θs ς θ ≤ ∑' k : ℕ, A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) * ς k ∧
      (∀ θ, 0 ≤ gW A K θs ς θ) ∧ ∀ θ, |WW' A K θs ς θ| ≤ gW A K θs ς θ := by
  have hs : ∀ θ, Summable (fun k => |Wk' A K θs ς k θ|) := by
    intro θ
    by_cases h : ∃ k, Act θs ς k θ
    · obtain ⟨k, hk⟩ := h
      refine summable_of_ne_finset_zero (s := {k}) fun j hj => ?_
      rw [Wk'_zero hς (fun ha => (Finset.mem_singleton.not.1 hj) (act_unique hς hsep ha hk)),
        abs_zero]
    · push_neg at h
      refine summable_of_ne_finset_zero (s := ∅) fun j _ => ?_
      rw [Wk'_zero hς (h j), abs_zero]
  have hint : Summable (fun k => ∫ θ, |Wk' A K θs ς k θ|) :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun θ => abs_nonneg _)
      (fun k => (Wk'_int hς hA hK k).2) hsum
  obtain ⟨hi, he⟩ := int_tsum_nonneg (fun k θ => abs_nonneg _) (fun k => (Wk'_int hς hA hK k).1)
    hs hint
  refine ⟨hi, ?_, fun θ => tsum_nonneg fun k => abs_nonneg _, fun θ => ?_⟩
  · unfold gW; rw [he]
    exact hint.tsum_le_tsum (fun k => (Wk'_int hς hA hK k).2) hsum
  · unfold gW
    by_cases h : ∃ k, Act θs ς k θ
    · obtain ⟨k, hk⟩ := h
      rw [WW'_eq hς hsep hk]
      exact (hs θ).le_tsum k (fun j _ => abs_nonneg _)
    · push_neg at h
      rw [WW'_zero hς hsep h, abs_zero]
      exact tsum_nonneg fun k => abs_nonneg _

end basic

end

end ReputationExit.CW


/-!
# PW2: the prior `p = h (1 + W̃) / Z` with symmetric comb wiggles, and Assumption 3.
-/

namespace ReputationExit.CW

open MeasureTheory Set Filter Topology Real
open ReputationExit.CN ReputationExit.PB

noncomputable section

variable {A K θs mu : ℝ} {sc : ℕ → ℝ}

/-- Symmetrized wiggles `W̃(θ) = W(θ) + W(2μ - θ)`. -/
def Wt (A K θs mu : ℝ) (sc : ℕ → ℝ) (θ : ℝ) : ℝ := WW A K θs sc θ + WW A K θs sc (2 * mu - θ)

/-- Its derivative. -/
def Wt' (A K θs mu : ℝ) (sc : ℕ → ℝ) (θ : ℝ) : ℝ :=
  WW' A K θs sc θ - WW' A K θs sc (2 * mu - θ)

/-- The dominating function. -/
def gt2 (A K θs mu : ℝ) (sc : ℕ → ℝ) (θ : ℝ) : ℝ := gW A K θs sc θ + gW A K θs sc (2 * mu - θ)

section
variable (hς : ∀ k, 0 < sc k) (hsep : ∀ k, sc (k + 1) * (2 * k + 5) ≤ sc k) (hA : 0 ≤ A)
include hς hsep hA

lemma Wt_hasDerivAt (θ : ℝ) : HasDerivAt (Wt A K θs mu sc) (Wt' A K θs mu sc θ) θ := by
  unfold Wt Wt'
  have h1 := WW_hasDerivAt hς hsep hA (K := K) (θs := θs) θ
  have h2 : HasDerivAt (fun θ => WW A K θs sc (2 * mu - θ)) (WW' A K θs sc (2 * mu - θ) * (-1)) θ :=
    (WW_hasDerivAt hς hsep hA (2 * mu - θ)).comp θ ((hasDerivAt_id θ).const_sub (2 * mu))
  exact (h1.add h2).congr_deriv (by ring)

lemma Wt_nonneg (θ : ℝ) : 0 ≤ Wt A K θs mu sc θ :=
  add_nonneg (WW_nonneg hς hsep hA θ) (WW_nonneg hς hsep hA _)

lemma Wt_le (θ : ℝ) : Wt A K θs mu sc θ ≤ 2 * (A * sc 0) := by
  unfold Wt; linarith [WW_le hς hsep hA (K := K) (θs := θs) θ, WW_le hς hsep hA (K := K) (θs := θs) (2 * mu - θ)]

lemma Wt_cont : Continuous (Wt A K θs mu sc) :=
  continuous_iff_continuousAt.2 fun θ => (Wt_hasDerivAt hς hsep hA θ).continuousAt

omit hς hsep hA in
lemma Wt_symm (x : ℝ) : Wt A K θs mu sc (mu + x) = Wt A K θs mu sc (mu - x) := by
  unfold Wt
  rw [show 2 * mu - (mu + x) = mu - x by ring, show 2 * mu - (mu - x) = mu + x by ring, add_comm]

lemma gt2_props (hK : 0 ≤ K)
    (hsum : Summable (fun k : ℕ => A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k)) :
    Integrable (gt2 A K θs mu sc) ∧
      ∫ θ, gt2 A K θs mu sc θ ≤ 2 * ∑' k : ℕ, A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k ∧
      (∀ θ, 0 ≤ gt2 A K θs mu sc θ) ∧ ∀ θ, |Wt' A K θs mu sc θ| ≤ gt2 A K θs mu sc θ := by
  obtain ⟨hi, hle, h0, hb⟩ := gW_props hς hsep hA hK hsum (θs := θs)
  have hi2 : Integrable (fun θ => gW A K θs sc (2 * mu - θ)) := hi.comp_sub_left (2 * mu)
  have he2 : ∫ θ, gW A K θs sc (2 * mu - θ) = ∫ θ, gW A K θs sc θ :=
    integral_sub_left_eq_self _ _ (2 * mu)
  refine ⟨hi.add hi2, ?_, fun θ => add_nonneg (h0 θ) (h0 _), fun θ => ?_⟩
  · unfold gt2; rw [integral_add hi hi2, he2]; linarith
  · unfold Wt' gt2
    calc |WW' A K θs sc θ - WW' A K θs sc (2 * mu - θ)|
        ≤ |WW' A K θs sc θ| + |WW' A K θs sc (2 * mu - θ)| := abs_sub _ _
      _ ≤ _ := add_le_add (hb θ) (hb _)

end

/-! ## The prior -/

/-- The normalizing constant. -/
def Zp (h : ℝ → ℝ) (A K θs mu : ℝ) (sc : ℕ → ℝ) : ℝ := ∫ t, h t * (1 + Wt A K θs mu sc t)

/-- The prior density. -/
def pr (h : ℝ → ℝ) (A K θs mu : ℝ) (sc : ℕ → ℝ) (θ : ℝ) : ℝ :=
  h θ * (1 + Wt A K θs mu sc θ) / Zp h A K θs mu sc

/-- Its derivative. -/
def pr' (h h' : ℝ → ℝ) (A K θs mu : ℝ) (sc : ℕ → ℝ) (θ : ℝ) : ℝ :=
  (h' θ * (1 + Wt A K θs mu sc θ) + h θ * Wt' A K θs mu sc θ) / Zp h A K θs mu sc

section prior
variable {h h' : ℝ → ℝ} {S Hb : ℝ}
  (hς : ∀ k, 0 < sc k) (hsep : ∀ k, sc (k + 1) * (2 * k + 5) ≤ sc k) (hA : 0 ≤ A)
  (hhd : ∀ t, HasDerivAt h (h' t) t) (hhpos : ∀ t, 0 < h t) (hhb : ∀ t, h t ≤ Hb)
  (hhi : Integrable h)
include hς hsep hA hhd hhpos hhb hhi

lemma hW_int : Integrable (fun t => h t * (1 + Wt A K θs mu sc t)) := by
  have hc : Continuous h := continuous_iff_continuousAt.2 fun t => (hhd t).continuousAt
  refine (hhi.mul_const (1 + 2 * (A * sc 0))).mono'
    (hc.mul (continuous_const.add (Wt_cont hς hsep hA))).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have h1 := Wt_nonneg hς hsep hA (K := K) (θs := θs) (mu := mu) t
  have h2 := Wt_le hς hsep hA (K := K) (θs := θs) (mu := mu) t
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hhpos t).le (by linarith))]
  exact mul_le_mul_of_nonneg_left (by linarith) (hhpos t).le

lemma Zp_pos : 0 < Zp h A K θs mu sc := by
  unfold Zp
  have hc : Continuous h := continuous_iff_continuousAt.2 fun t => (hhd t).continuousAt
  have hp : ∀ t, 0 < h t * (1 + Wt A K θs mu sc t) := fun t =>
    mul_pos (hhpos t) (by linarith [Wt_nonneg hς hsep hA (K := K) (θs := θs) (mu := mu) t])
  rw [integral_pos_iff_support_of_nonneg (fun t => (hp t).le) (hW_int hς hsep hA hhd hhpos hhb hhi)]
  have : Function.support (fun t => h t * (1 + Wt A K θs mu sc t)) = univ := by
    ext t; simp only [Function.mem_support, mem_univ, iff_true]; exact (hp t).ne'
  rw [this]; simp

lemma pr_hasDerivAt (t : ℝ) : HasDerivAt (pr h A K θs mu sc) (pr' h h' A K θs mu sc t) t := by
  unfold pr pr'
  have h2 : HasDerivAt (fun t => 1 + Wt A K θs mu sc t) (Wt' A K θs mu sc t) t :=
    (Wt_hasDerivAt hς hsep hA t).const_add 1
  exact ((hhd t).mul h2).div_const (Zp h A K θs mu sc)

lemma pr_pos (t : ℝ) : 0 < pr h A K θs mu sc t := by
  unfold pr
  exact div_pos (mul_pos (hhpos t) (by linarith [Wt_nonneg hς hsep hA (K := K) (θs := θs) (mu := mu) t]))
    (Zp_pos hς hsep hA hhd hhpos hhb hhi)

lemma pr_bdd : BddAbove (Set.range (pr h A K θs mu sc)) := by
  refine ⟨Hb * (1 + 2 * (A * sc 0)) / Zp h A K θs mu sc, ?_⟩
  rintro _ ⟨t, rfl⟩
  unfold pr
  have hZ := Zp_pos hς hsep hA hhd hhpos hhb hhi (K := K) (θs := θs) (mu := mu)
  apply div_le_div_of_nonneg_right _ hZ.le
  have h1 := Wt_nonneg hς hsep hA (K := K) (θs := θs) (mu := mu) t
  have h2 := Wt_le hς hsep hA (K := K) (θs := θs) (mu := mu) t
  exact mul_le_mul (hhb t) (by linarith) (by linarith) (le_trans (hhpos t).le (hhb t))

lemma pr_int : Integrable (pr h A K θs mu sc) :=
  (hW_int hς hsep hA hhd hhpos hhb hhi).div_const _

lemma pr_one : ∫ t, pr h A K θs mu sc t = 1 := by
  unfold pr
  rw [integral_div]
  exact div_self (Zp_pos hς hsep hA hhd hhpos hhb hhi).ne'

lemma pr_symm (hhs : ∀ x, h (mu + x) = h (mu - x)) (x : ℝ) :
    pr h A K θs mu sc (mu + x) = pr h A K θs mu sc (mu - x) := by
  unfold pr; rw [hhs, Wt_symm]

lemma pr'_bound (hS : ∀ t, |h' t| ≤ S * h t) (hS0 : 0 ≤ S) (hK : 0 ≤ K)
    (hsum : Summable (fun k : ℕ => A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k))
    (t : ℝ) : |pr' h h' A K θs mu sc t| ≤ (S + gt2 A K θs mu sc t) * pr h A K θs mu sc t := by
  unfold pr pr'
  have hZ := Zp_pos hς hsep hA hhd hhpos hhb hhi (K := K) (θs := θs) (mu := mu)
  have h1 := Wt_nonneg hς hsep hA (K := K) (θs := θs) (mu := mu) t
  have hg := (gt2_props hς hsep hA hK hsum (θs := θs) (mu := mu)).2.2.2 t
  have hg0 := (gt2_props hς hsep hA hK hsum (θs := θs) (mu := mu)).2.2.1 t
  rw [abs_div, abs_of_pos hZ, mul_div_assoc']
  apply div_le_div_of_nonneg_right _ hZ.le
  have hpos := hhpos t
  calc |h' t * (1 + Wt A K θs mu sc t) + h t * Wt' A K θs mu sc t|
      ≤ |h' t| * (1 + Wt A K θs mu sc t) + h t * |Wt' A K θs mu sc t| := by
        calc _ ≤ |h' t * (1 + Wt A K θs mu sc t)| + |h t * Wt' A K θs mu sc t| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < 1 + Wt A K θs mu sc t),
                abs_of_pos hpos]
    _ ≤ S * h t * (1 + Wt A K θs mu sc t) + h t * gt2 A K θs mu sc t := by
        gcongr; exact hS t
    _ ≤ (S + gt2 A K θs mu sc t) * (h t * (1 + Wt A K θs mu sc t)) := by
        nlinarith [mul_nonneg hg0 (mul_nonneg hpos.le h1)]

end prior

/-- **Assumption 3 for comb-wiggle priors under tail comb noise.** -/
theorem a3_wiggle (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K) (cmax : ℝ) (hcmax : 0 < cmax)
    (kappa : ℝ → ℝ) (mu : ℝ) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (h h' : ℝ → ℝ) (S Hb : ℝ)
    (hhd : ∀ t, HasDerivAt h (h' t) t) (hhpos : ∀ t, 0 < h t) (hhb : ∀ t, h t ≤ Hb)
    (hhi : Integrable h) (hhs : ∀ x, h (mu + x) = h (mu - x)) (hS : ∀ t, |h' t| ≤ S * h t)
    (hS0 : 0 ≤ S) (A θs : ℝ) (hA : 0 ≤ A) (sc : ℕ → ℝ) (hς : ∀ k, 0 < sc k)
    (hsep : ∀ k, sc (k + 1) * (2 * k + 5) ≤ sc k)
    (hsum : Summable (fun k : ℕ => A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k))
    (hG : 2 * ∑' k : ℕ, A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k ≤
      1 / (768 * (1 + 2 * a) ^ 4))
    (ς : ℝ) (hς0 : 0 < ς) (hSς : S * ς ≤ 1 / (64 * (1 + 2 * a) ^ 2)) :
    (⟨cmax, hcmax, kappa, mu, pr h A K θs mu sc, qtail a K⟩ : RegimeGame).Assumption3 ς := by
  obtain ⟨hgi, hgle, hg0, -⟩ := gt2_props hς hsep hA hK hsum (θs := θs) (mu := mu)
  exact a3_tail a K ha hK cmax hcmax kappa mu (pr h A K θs mu sc) (pr' h h' A K θs mu sc)
    (gt2 A K θs mu sc) S _ ς hς0 (pr_hasDerivAt hς hsep hA hhd hhpos hhb hhi)
    (pr_pos hς hsep hA hhd hhpos hhb hhi) (pr_bdd hς hsep hA hhd hhpos hhb hhi)
    (pr_int hς hsep hA hhd hhpos hhb hhi) (pr_one hς hsep hA hhd hhpos hhb hhi)
    (pr_symm hς hsep hA hhd hhpos hhb hhi hhs) hmu hg0 hgi le_rfl
    (pr'_bound hς hsep hA hhd hhpos hhb hhi hS hS0 hK hsum) hS0 hSς (hgle.trans hG)

end

end ReputationExit.CW


/-!
# CF2: the resonance term of the `k`-th prior wiggle against the `(k+1)`-st noise packet.

At noise level `ς = sc k` the signed posterior mass receives the contribution
`∫ h W_k q((y-t)/ς) dt = Z0(y) + Π(y)`, where `Z0` uses the smooth part `sech/Zn` of the noise and
`Π` the comb packet.  On the lattice `y = θs + ς j/(2M)` the term `Π` vanishes exactly for odd `j`
and is bounded below by an explicit positive constant for even `j`.
-/

namespace ReputationExit.CF

open MeasureTheory Set Filter Topology Real
open ReputationExit.CN ReputationExit.PB ReputationExit.CW ReputationExit.QS

noncomputable section

lemma sech_ge (e : ℝ) : exp (-|e|) ≤ 1 / cosh e := by
  have := qu_ge (g := fun _ => (0 : ℝ)) (fun _ => le_rfl) e
  unfold qu at this; simp only [add_zero, mul_one] at this; exact this

lemma sech_le (e : ℝ) : 1 / cosh e ≤ 2 * exp (-|e|) := by
  have := qu_le (g := fun _ => (0 : ℝ)) (b := 0) (fun _ => le_rfl) (fun _ => le_rfl) e
  unfold qu at this; simp only [add_zero, mul_one, one_mul] at this; exact this

lemma sech_pos (e : ℝ) : 0 < 1 / cosh e := one_div_pos.2 (cosh_pos e)

lemma sech_hasDerivAt (x : ℝ) : HasDerivAt (fun e => 1 / cosh e) (-(sinh x / cosh x ^ 2)) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  have h2 : HasDerivAt (fun e => 1 / cosh e) ((0 * cosh x - 1 * sinh x) / cosh x ^ 2) x := h
  rw [show -(sinh x / cosh x ^ 2) = (0 * cosh x - 1 * sinh x) / cosh x ^ 2 by ring]
  exact h2

lemma abs_sinh_le_cosh (x : ℝ) : |sinh x| ≤ cosh x := by
  have h := cosh_sq x
  have hc := cosh_pos x
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (sinh x)]

/-- `sech` is `2 e^{-E}`-Lipschitz on `[E, ∞)`. -/
lemma sech_lip {E e e' : ℝ} (hE : 0 ≤ E) (he : E ≤ e) (hee : e ≤ e') :
    |1 / cosh e' - 1 / cosh e| ≤ 2 * exp (-E) * (e' - e) := by
  rcases eq_or_lt_of_le hee with h | h
  · subst h; simp
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun e => 1 / cosh e)
    (fun x => -(sinh x / cosh x ^ 2)) h
    (fun x _ => (sech_hasDerivAt x).continuousAt.continuousWithinAt)
    (fun x _ => sech_hasDerivAt x)
  have hpos : 0 < e' - e := by linarith
  have heq : 1 / cosh e' - 1 / cosh e = -(sinh c / cosh c ^ 2) * (e' - e) := by
    rw [hcd]; field_simp
  rw [heq, abs_mul, abs_of_pos hpos]
  refine mul_le_mul_of_nonneg_right ?_ hpos.le
  have hcp := cosh_pos c
  have h1 : |-(sinh c / cosh c ^ 2)| ≤ 1 / cosh c := by
    rw [abs_neg, abs_div, abs_of_pos (pow_pos hcp 2), div_le_div_iff₀ (pow_pos hcp 2) hcp]
    nlinarith [abs_sinh_le_cosh c]
  have h2 := sech_le c
  have h3 : exp (-|c|) ≤ exp (-E) := by
    apply exp_le_exp.2
    have : E ≤ |c| := le_trans (le_trans he hc.1.le) (le_abs_self c)
    linarith
  linarith

/-! ## The comb integral -/

lemma max_sq_sq (x : ℝ) : (max x 0 ^ 2) ^ 2 + (max (-x) 0 ^ 2) ^ 2 = x ^ 4 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -x)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith : -x ≤ 0)]; ring

lemma Bc_sq_sum (v : ℝ) :
    1 / 2 ≤ Bc v ^ 2 + Bc (v + 1 / 4) ^ 2 + Bc (v + 1 / 2) ^ 2 + Bc (v + 3 / 4) ^ 2 := by
  unfold Bc psi
  have e1 : cos (2 * π * (v + 1 / 4)) = -sin (2 * π * v) := by
    rw [show 2 * π * (v + 1 / 4) = 2 * π * v + π / 2 by ring, cos_add_pi_div_two]
  have e2 : cos (2 * π * (v + 1 / 2)) = -cos (2 * π * v) := by
    rw [show 2 * π * (v + 1 / 2) = 2 * π * v + π by ring, cos_add_pi]
  have e3 : cos (2 * π * (v + 3 / 4)) = sin (2 * π * v) := by
    rw [show 2 * π * (v + 3 / 4) = (2 * π * v + π / 2) + π by ring, cos_add_pi,
      cos_add_pi_div_two, neg_neg]
  rw [e1, e2, e3]
  have h1 := max_sq_sq (cos (2 * π * v))
  have h2 := max_sq_sq (sin (2 * π * v))
  have hcs := sin_sq_add_cos_sq (2 * π * v)
  have key : 1 / 2 ≤ cos (2 * π * v) ^ 4 + sin (2 * π * v) ^ 4 := by
    have hid : cos (2 * π * v) ^ 4 + sin (2 * π * v) ^ 4 =
        ((sin (2 * π * v) ^ 2 + cos (2 * π * v) ^ 2) ^ 2 +
          (cos (2 * π * v) ^ 2 - sin (2 * π * v) ^ 2) ^ 2) / 2 := by ring
    rw [hid, hcs]
    nlinarith [sq_nonneg (cos (2 * π * v) ^ 2 - sin (2 * π * v) ^ 2)]
  linarith

lemma int_comb {M : ℝ} (hM : 8 ≤ M) : 1 / 64 ≤ ∫ u in (3 / 8 : ℝ)..(5 / 8), Bc (M * u) ^ 2 := by
  have hM0 : 0 < M := by linarith
  set F : ℝ → ℝ := fun u => Bc (M * u) ^ 2 with hF
  have hFc : Continuous F := (Bc_cont.comp (continuous_const.mul continuous_id)).pow 2
  have hF0 : ∀ u, 0 ≤ F u := fun u => sq_nonneg _
  have hM8 : 1 / M ≤ 1 / 8 := by rw [div_le_div_iff₀ hM0 (by norm_num)]; linarith
  have hb : (3 / 8 : ℝ) ≤ 5 / 8 - 1 / M := by linarith
  have hshift : ∀ r : ℝ, 0 ≤ r → r ≤ 3 →
      ∫ u in (3 / 8 : ℝ)..(5 / 8 - 1 / M), Bc (M * u + r / 4) ^ 2 ≤
        ∫ u in (3 / 8 : ℝ)..(5 / 8), F u := by
    intro r hr0 hr3
    have e : ∀ u, Bc (M * u + r / 4) ^ 2 = F (u + r / (4 * M)) := fun u => by
      simp only [hF]; congr 2; field_simp
    simp_rw [e]
    rw [intervalIntegral.integral_comp_add_right F (r / (4 * M))]
    have hd0 : 0 ≤ r / (4 * M) := by positivity
    have hd1 : r / (4 * M) ≤ 1 / M := by
      rw [div_le_div_iff₀ (by positivity) hM0]; nlinarith
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    · exact Eventually.of_forall fun u => hF0 u
    · exact hFc.intervalIntegrable _ _
  have hci : ∀ r : ℝ, IntervalIntegrable (fun u => Bc (M * u + r / 4) ^ 2) volume (3 / 8 : ℝ)
      (5 / 8 - 1 / M) := fun r =>
    ((Bc_cont.comp ((continuous_const.mul continuous_id).add continuous_const)).pow 2
      ).intervalIntegrable _ _
  have hsum : ∫ u in (3 / 8 : ℝ)..(5 / 8 - 1 / M), (1 / 2 : ℝ) ≤
      ∫ u in (3 / 8 : ℝ)..(5 / 8 - 1 / M), (Bc (M * u + 0 / 4) ^ 2 + Bc (M * u + 1 / 4) ^ 2 +
        Bc (M * u + 2 / 4) ^ 2 + Bc (M * u + 3 / 4) ^ 2) := by
    apply intervalIntegral.integral_mono_on hb intervalIntegrable_const
    · exact (((hci 0).add (hci 1)).add (hci 2)).add (hci 3)
    · intro u _
      have := Bc_sq_sum (M * u)
      norm_num at this ⊢
      linarith
  rw [intervalIntegral.integral_add (((hci 0).add (hci 1)).add (hci 2)) (hci 3),
    intervalIntegral.integral_add ((hci 0).add (hci 1)) (hci 2),
    intervalIntegral.integral_add (hci 0) (hci 1), intervalIntegral.integral_const,
    smul_eq_mul] at hsum
  have s0 := hshift 0 le_rfl (by norm_num)
  have s1 := hshift 1 (by norm_num) (by norm_num)
  have s2 := hshift 2 (by norm_num) (by norm_num)
  have s3 := hshift 3 (by norm_num) (by norm_num)
  have : (5 / 8 - 1 / M - 3 / 8) * (1 / 2) ≤ 4 * ∫ u in (3 / 8 : ℝ)..(5 / 8), F u := by linarith
  have h16 : 1 / 16 ≤ (5 / 8 - 1 / M - 3 / 8) * (1 / 2) := by nlinarith
  linarith

/-! ## Integrability from an indicator bound -/

lemma int_of_ind {φ : ℝ → ℝ} (hφ : Continuous φ) {L R C : ℝ}
    (hb : ∀ t, |φ t| ≤ (Ioo L R).indicator (fun _ => C) t) : Integrable φ := by
  have hI : Integrable ((Ioo L R).indicator (fun _ => C)) :=
    (integrableOn_const (μ := volume) (s := Ioo L R) (C := C) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioo
  exact hI.mono' hφ.aestronglyMeasurable (Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs]; exact hb t)

lemma int_le_of_ind {φ : ℝ → ℝ} (hφ : Continuous φ) {L R C : ℝ} (hLR : L ≤ R)
    (hb : ∀ t, |φ t| ≤ (Ioo L R).indicator (fun _ => C) t) : ∫ t, φ t ≤ C * (R - L) := by
  have hI : Integrable ((Ioo L R).indicator (fun _ => C)) :=
    (integrableOn_const (μ := volume) (s := Ioo L R) (C := C) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioo
  have h1 := integral_mono (int_of_ind hφ hb) hI (fun t => (le_abs_self _).trans (hb t))
  rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le hLR,
    smul_eq_mul] at h1
  linarith


lemma int_abs_le_of_ind {φ : ℝ → ℝ} (hφ : Continuous φ) {L R C : ℝ} (hLR : L ≤ R)
    (hb : ∀ t, |φ t| ≤ (Ioo L R).indicator (fun _ => C) t) : |∫ t, φ t| ≤ C * (R - L) := by
  refine (abs_integral_le_integral_abs).trans ?_
  exact int_le_of_ind hφ.abs hLR (fun t => by rw [abs_abs]; exact hb t)

lemma FF_neg_zero {K e : ℝ} (he : 0 ≤ e) : FF K (-e) = 0 := by
  rw [FF_eq (x := -e) (by simp) K]
  unfold tp
  apply Pk_zero_of
  simp only [mem_Ioo, not_and_or, not_lt]
  left
  have : (0 : ℝ) ≤ ((nidx (-e) : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

lemma FF_at {K : ℝ} {n : ℕ} {e : ℝ} (he : e - 2 * ((n : ℕ) : ℝ) ∈ Ioo (1 / 8 : ℝ) (7 / 8)) :
    FF K e = tp K n e := by
  rw [FF_eq (x := e) (by simp) K]
  congr 1
  unfold nidx
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [Nat.floor_eq_iff (by linarith [he.1])]
  constructor <;> linarith [he.1, he.2]

lemma env_ge {x r : ℝ} (hr : r ≤ 1) (hx : |4 * (x - 1 / 2)| ≤ r) : (1 - r ^ 2) ^ 2 ≤ env x := by
  unfold env phi psi
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hx
  have hv : (4 * (x - 1 / 2)) ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h1 : 0 ≤ 1 - r ^ 2 := by nlinarith
  rw [max_eq_left (by linarith)]
  exact pow_le_pow_left₀ h1 (by linarith) 2

/-! ## The `k`-th wiggle against the noise -/

section wig
variable (h : ℝ → ℝ) (A K θs a : ℝ) (sc : ℕ → ℝ) (k : ℕ)

/-- `h W_k`. -/
def gk (t : ℝ) : ℝ := h t * Wk A K θs sc k t

/-- Smooth part of the resonance term. -/
def Z0 (y : ℝ) : ℝ := ∫ t, gk h A K θs sc k t * (1 / cosh ((y - t) / sc k) / Zn (gt a K))

/-- Comb part of the resonance term. -/
def Pi (y : ℝ) : ℝ := ∫ t, gk h A K θs sc k t *
  (a / Zn (gt a K) * (1 / cosh ((y - t) / sc k) * tp K (k + 1) ((y - t) / sc k)))

variable {h A K θs a sc k}

lemma Wk_ne_supp {t : ℝ} (ht : Wk A K θs sc k t ≠ 0) :
    (θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  by_contra hc
  apply ht
  unfold Wk tp
  rw [Pk_zero_of hc]; ring

lemma act_iff {t : ℝ} : Act θs sc k t ↔ t ∈ Ioo (θs - sc k * (2 * k + 3)) (θs - sc k * (2 * k + 2)) := by
  unfold Act; simp only [mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

section hyps
variable (hς : ∀ j, 0 < sc j) (hA : 0 ≤ A) (ha : 0 ≤ a) (hhc : Continuous h)
  (hh0 : ∀ t, 0 ≤ h t) {hhi : ℝ} (hhi_le : ∀ t, Act θs sc k t → h t ≤ hhi)

include hς hA hh0 hhi_le in
lemma gk_ind (C : ℝ) (hC : 0 ≤ C) (w : ℝ → ℝ) (hw : ∀ t, Wk A K θs sc k t ≠ 0 → |w t| ≤ C) (t : ℝ) :
    |gk h A K θs sc k t * w t| ≤
      (Ioo (θs - sc k * (2 * k + 3)) (θs - sc k * (2 * k + 2))).indicator
        (fun _ => hhi * (A * sc k) * C) t := by
  by_cases hW : Wk A K θs sc k t = 0
  · have : gk h A K θs sc k t = 0 := by unfold gk; rw [hW, mul_zero]
    rw [this, zero_mul, abs_zero]
    by_cases hm : t ∈ Ioo (θs - sc k * (2 * k + 3)) (θs - sc k * (2 * k + 2))
    · rw [indicator_of_mem hm]
      have hact := act_iff.2 hm
      have h1 := hhi_le t hact
      have h2 := hh0 t
      exact mul_nonneg (mul_nonneg (h2.trans h1) (mul_nonneg hA (hς k).le)) hC
    · rw [indicator_of_notMem hm]
  · have hact : Act θs sc k t := act_of_tp hς (Wk_ne_supp hW)
    rw [indicator_of_mem (act_iff.1 hact)]
    have h1 := hhi_le t hact
    have h2 := hh0 t
    have h3 := Wk_nonneg (K := K) (θs := θs) hς hA k t
    have h4 := Wk_le (K := K) (θs := θs) hς hA k t
    have h5 := hw t hW
    unfold gk
    rw [abs_mul, abs_mul, abs_of_nonneg h2, abs_of_nonneg h3]
    have : h t * Wk A K θs sc k t ≤ hhi * (A * sc k) := mul_le_mul h1 h4 h3 (h2.trans h1)
    calc h t * Wk A K θs sc k t * |w t| ≤ hhi * (A * sc k) * |w t| :=
          mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by
          have := mul_nonneg h2 h3; linarith)

include hς hhc in
lemma gk_cont : Continuous (gk h A K θs sc k) := hhc.mul (Wk_cont hς k)

include hς hA hh0 hhi_le hhc in
lemma gkw_int (w : ℝ → ℝ) (hwc : Continuous w) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ t, |w t| ≤ C) :
    Integrable (fun t => gk h A K θs sc k t * w t) :=
  int_of_ind ((gk_cont hς hhc).mul hwc) (gk_ind hς hA hh0 hhi_le C hC w (fun t _ => hw t))

omit hhi_le in
include hς in
lemma e_mem {y t : ℝ} (hW : Wk A K θs sc k t ≠ 0) (hy : |y - θs| ≤ sc k / 8) :
    (y - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ) ∈ Ioo (1 / 8 : ℝ) (7 / 8) := by
  have hσ := hς k
  have hu := Wk_ne_supp hW
  have hy' : |(y - θs) / sc k| ≤ 1 / 8 := by
    rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ]; linarith
  have hed : (y - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ) =
      ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ)) + (y - θs) / sc k := by
    field_simp; ring
  rw [hed]
  have := abs_le.1 hy'
  constructor <;> linarith [hu.1, hu.2]

lemma sech_div_le (hZ : 0 < Zn (gt a K)) (e : ℝ) : |1 / cosh e / Zn (gt a K)| ≤ 1 / Zn (gt a K) := by
  rw [abs_of_nonneg (div_nonneg (sech_pos e).le hZ.le)]
  apply div_le_div_of_nonneg_right _ hZ.le
  rw [div_le_one (cosh_pos e)]; exact one_le_cosh e

lemma comb_le (ha : 0 ≤ a) (hZ : 0 < Zn (gt a K)) (e : ℝ) :
    |a / Zn (gt a K) * (1 / cosh e * tp K (k + 1) e)| ≤ a / Zn (gt a K) := by
  have h1 : 1 / cosh e ≤ 1 := by rw [div_le_one (cosh_pos e)]; exact one_le_cosh e
  have h2 := sech_pos e
  have h3 : 0 ≤ tp K (k + 1) e := Pk_nonneg _ _
  have h4 : tp K (k + 1) e ≤ 1 := Pk_le_one _ _
  have h5 : 0 ≤ a / Zn (gt a K) := div_nonneg ha hZ.le
  rw [abs_of_nonneg (mul_nonneg h5 (mul_nonneg h2.le h3))]
  calc a / Zn (gt a K) * (1 / cosh e * tp K (k + 1) e) ≤ a / Zn (gt a K) * (1 * 1) := by
        gcongr
    _ = _ := by ring

include hς hA ha hhc hh0 hhi_le in
/-- `∫ h W_k q = Z0 + Π` near `θs`. -/
lemma split (y : ℝ) (hy : |y - θs| ≤ sc k / 8) :
    ∫ t, gk h A K θs sc k t * qtail a K ((y - t) / sc k) =
      Z0 h A K θs a sc k y + Pi h A K θs a sc k y := by
  have hZ : 0 < Zn (gt a K) := Zn_pos gt_cont (gt_nonneg ha) (gt_le ha)
  have hpt : ∀ t, gk h A K θs sc k t * qtail a K ((y - t) / sc k) =
      gk h A K θs sc k t * (1 / cosh ((y - t) / sc k) / Zn (gt a K)) +
      gk h A K θs sc k t * (a / Zn (gt a K) * (1 / cosh ((y - t) / sc k) *
        tp K (k + 1) ((y - t) / sc k))) := by
    intro t
    by_cases hW : Wk A K θs sc k t = 0
    · simp [gk, hW]
    have hmem := e_mem hς hW hy
    have hepos : 0 ≤ (y - t) / sc k := by
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith [hmem.1]
    have hq : qtail a K ((y - t) / sc k) = 1 / cosh ((y - t) / sc k) / Zn (gt a K) +
        a / Zn (gt a K) * (1 / cosh ((y - t) / sc k) * tp K (k + 1) ((y - t) / sc k)) := by
      unfold qtail qn qu
      rw [show gt a K ((y - t) / sc k) = a * (FF K ((y - t) / sc k) + FF K (-((y - t) / sc k)))
        from rfl, FF_at hmem, FF_neg_zero hepos]
      field_simp; ring
    rw [hq]; ring
  simp_rw [hpt]
  have hc1 : Continuous (fun t => 1 / cosh ((y - t) / sc k) / Zn (gt a K)) := by
    have : Continuous (fun t => (y - t) / sc k) := (continuous_const.sub continuous_id).div_const _
    exact (continuous_const.div (continuous_cosh.comp this) (fun t => (cosh_pos _).ne')).div_const _
  have hc2 : Continuous (fun t => a / Zn (gt a K) * (1 / cosh ((y - t) / sc k) *
      tp K (k + 1) ((y - t) / sc k))) := by
    have : Continuous (fun t => (y - t) / sc k) := (continuous_const.sub continuous_id).div_const _
    refine continuous_const.mul ((continuous_const.div (continuous_cosh.comp this)
      (fun t => (cosh_pos _).ne')).mul ?_)
    exact ((Pk_cont _).comp (this.sub continuous_const))
  rw [integral_add (gkw_int hς hA hhc hh0 hhi_le _ hc1 _ (one_div_pos.2 hZ).le
      (fun t => sech_div_le hZ _))
    (gkw_int hς hA hhc hh0 hhi_le _ hc2 _ (div_nonneg ha hZ.le) (fun t => comb_le ha hZ _))]
  rfl

omit hhi_le in
include hς in
lemma Pi_integrand (c t : ℝ) :
    gk h A K θs sc k t * (a / Zn (gt a K) * (1 / cosh ((θs + sc k * c - t) / sc k) *
      tp K (k + 1) ((θs + sc k * c - t) / sc k))) =
    a / Zn (gt a K) * (h t * (A * sc k)) * (1 / cosh ((θs + sc k * c - t) / sc k)) *
      (env ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ)) *
        env ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ) + c)) *
      (Bc (Mf K (k + 1) * ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ))) *
        Bc (Mf K (k + 1) * ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ)) + Mf K (k + 1) * c)) := by
  have hσ := (hς k).ne'
  unfold gk Wk tp Pk
  have e1 : (θs + sc k * c - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ) =
      (θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ) + c := by field_simp; ring
  rw [e1, mul_add]; ring

omit hhi_le in
include hς in
/-- Exact cancellation at odd lattice points. -/
lemma Pi_odd (hM : Mf K (k + 1) ≠ 0) (i : ℤ) :
    Pi h A K θs a sc k (θs + sc k * ((2 * i + 1) / (2 * Mf K (k + 1)))) = 0 := by
  unfold Pi
  have hz : ∀ t, gk h A K θs sc k t * (a / Zn (gt a K) *
      (1 / cosh ((θs + sc k * ((2 * i + 1) / (2 * Mf K (k + 1))) - t) / sc k) *
      tp K (k + 1) ((θs + sc k * ((2 * i + 1) / (2 * Mf K (k + 1))) - t) / sc k))) = 0 := by
    intro t
    rw [Pi_integrand hς]
    set v := Mf K (k + 1) * ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ))
    have e : v + Mf K (k + 1) * ((2 * i + 1) / (2 * Mf K (k + 1))) = (v + 1 / 2) + (i : ℝ) := by
      field_simp; ring
    rw [e, Bc_periodic, Bc_anti]; ring
  simp only [hz, integral_zero]

include hς hA ha hhc hh0 hhi_le in
/-- Positive resonance at even lattice points. -/
lemma Pi_even {hlo : ℝ} (hlo_le : ∀ t, Act θs sc k t → hlo ≤ h t) (hhlo : 0 ≤ hlo)
    (hM8 : 8 ≤ Mf K (k + 1)) (i : ℤ) (hi : |(i : ℝ) / Mf K (k + 1)| ≤ 1 / 16) :
    a * A * hlo * sc k ^ 2 * exp (-(2 * k + 3)) * (441 / 262144) / Zn (gt a K) ≤
      Pi h A K θs a sc k (θs + sc k * ((i : ℝ) / Mf K (k + 1))) := by
  have hσ := hς k
  have hZ : 0 < Zn (gt a K) := Zn_pos gt_cont (gt_nonneg ha) (gt_le ha)
  set M := Mf K (k + 1) with hMdef
  have hM0 : 0 < M := by linarith
  set c := (i : ℝ) / M with hc
  have hMc : M * c = i := by rw [hc]; field_simp
  have hca := abs_le.1 hi
  set F : ℝ → ℝ := fun t => gk h A K θs sc k t * (a / Zn (gt a K) *
      (1 / cosh ((θs + sc k * c - t) / sc k) * tp K (k + 1) ((θs + sc k * c - t) / sc k)))
    with hF
  have hFe : ∀ t, F t = a / Zn (gt a K) * (h t * (A * sc k)) *
      (1 / cosh ((θs + sc k * c - t) / sc k)) *
      (env ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ)) *
        env ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ) + c)) *
      (Bc (M * ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ))) ^ 2) := by
    intro t
    simp only [hF]
    rw [Pi_integrand hς, hMc, Bc_periodic]; ring
  have hF0 : ∀ t, 0 ≤ F t := by
    intro t; rw [hFe]
    have := sech_pos ((θs + sc k * c - t) / sc k)
    have := env_nonneg ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ))
    have := env_nonneg ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ) + c)
    have := hh0 t
    have : 0 ≤ a / Zn (gt a K) := div_nonneg ha hZ.le
    positivity
  have hc2 : Continuous (fun t => a / Zn (gt a K) * (1 / cosh ((θs + sc k * c - t) / sc k) *
      tp K (k + 1) ((θs + sc k * c - t) / sc k))) := by
    have : Continuous (fun t => (θs + sc k * c - t) / sc k) :=
      (continuous_const.sub continuous_id).div_const _
    refine continuous_const.mul ((continuous_const.div (continuous_cosh.comp this)
      (fun t => (cosh_pos _).ne')).mul ?_)
    exact ((Pk_cont _).comp (this.sub continuous_const))
  have hFi : Integrable F :=
    gkw_int hς hA hhc hh0 hhi_le _ hc2 _ (div_nonneg ha hZ.le) (fun t => comb_le ha hZ _)
  set L := θs - sc k * (2 * k + 2 + 5 / 8)
  set R := θs - sc k * (2 * k + 2 + 3 / 8)
  have hLR : L ≤ R := by
    have := hσ.le; simp only [L, R]; nlinarith
  set G : ℝ → ℝ := fun v => Bc (M * v) ^ 2 with hG
  set C1 := a / Zn (gt a K) * (hlo * (A * sc k)) * exp (-(2 * k + 3)) * (9 / 16 * (49 / 256))
  have hC1 : 0 ≤ C1 := by
    have : 0 ≤ a / Zn (gt a K) := div_nonneg ha hZ.le
    have := hσ.le
    positivity
  have hpt : ∀ t ∈ Ioc L R, C1 * G ((θs / sc k - 2 * ((k + 1 : ℕ) : ℝ)) - t / sc k) ≤ F t := by
    intro t ht
    have hx1 : 2 * k + 2 + 3 / 8 ≤ (θs - t) / sc k := by
      rw [le_div_iff₀ hσ]; simp only [R] at ht; linarith [ht.2]
    have hx2 : (θs - t) / sc k < 2 * k + 2 + 5 / 8 := by
      rw [div_lt_iff₀ hσ]; simp only [L] at ht; linarith [ht.1]
    have hk1 : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
    set u := (θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ) with hu
    have hu1 : 3 / 8 ≤ u := by rw [hu, hk1]; linarith
    have hu2 : u < 5 / 8 := by rw [hu, hk1]; linarith
    have hact : Act θs sc k t := by
      unfold Act
      constructor
      · rw [← lt_div_iff₀' hσ]; linarith
      · rw [← div_lt_iff₀' hσ]; linarith
    have hGe : G ((θs / sc k - 2 * ((k + 1 : ℕ) : ℝ)) - t / sc k) = Bc (M * u) ^ 2 := by
      simp only [hG, hu]; congr 3; field_simp; ring
    rw [hGe, hFe]
    have he1 : (θs + sc k * c - t) / sc k = (θs - t) / sc k + c := by field_simp; ring
    have hexp : exp (-(2 * k + 3)) ≤ 1 / cosh ((θs + sc k * c - t) / sc k) := by
      refine le_trans ?_ (sech_ge _)
      apply exp_le_exp.2
      rw [he1]
      have : |(θs - t) / sc k + c| ≤ 2 * k + 3 := by
        rw [abs_le]; constructor <;> linarith
      linarith
    have hen1 : 9 / 16 ≤ env u := by
      have := env_ge (x := u) (r := 1 / 2) (by norm_num) (by rw [abs_le]; constructor <;> linarith)
      norm_num at this ⊢; linarith
    have hen2 : 49 / 256 ≤ env (u + c) := by
      have := env_ge (x := u + c) (r := 3 / 4) (by norm_num) (by rw [abs_le]; constructor <;> linarith)
      norm_num at this ⊢; linarith
    have hh := hlo_le t hact
    have hZa : 0 ≤ a / Zn (gt a K) := div_nonneg ha hZ.le
    have hAσ : 0 ≤ A * sc k := mul_nonneg hA hσ.le
    simp only [C1]
    have hB := sq_nonneg (Bc (M * u))
    have s1 : a / Zn (gt a K) * (hlo * (A * sc k)) ≤ a / Zn (gt a K) * (h t * (A * sc k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hAσ) hZa
    have s2 : (9 / 16 : ℝ) * (49 / 256) ≤ env u * env (u + c) :=
      mul_le_mul hen1 hen2 (by norm_num) (by linarith)
    have s0 : 0 ≤ a / Zn (gt a K) * (hlo * (A * sc k)) := mul_nonneg hZa (mul_nonneg hhlo hAσ)
    have s3 := mul_le_mul s1 hexp (exp_pos _).le (s0.trans s1)
    have s4 := mul_le_mul s3 s2 (by norm_num) (mul_nonneg (s0.trans s1) (sech_pos _).le)
    exact mul_le_mul_of_nonneg_right s4 hB
  have h1 : ∫ t in Ioc L R, F t ≤ ∫ t, F t :=
    setIntegral_le_integral hFi (Eventually.of_forall hF0)
  have hGc : Continuous G := (Bc_cont.comp (continuous_const.mul continuous_id)).pow 2
  have hGi : IntegrableOn (fun t => C1 * G ((θs / sc k - 2 * ((k + 1 : ℕ) : ℝ)) - t / sc k))
      (Ioc L R) := by
    refine Continuous.integrableOn_Ioc ?_
    exact continuous_const.mul (hGc.comp (continuous_const.sub (continuous_id.div_const _)))
  have h2 := setIntegral_mono_on hGi hFi.integrableOn measurableSet_Ioc hpt
  have h3 : ∫ t in Ioc L R, C1 * G ((θs / sc k - 2 * ((k + 1 : ℕ) : ℝ)) - t / sc k) =
      C1 * (sc k * ∫ v in (3 / 8 : ℝ)..(5 / 8), G v) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hLR,
      intervalIntegral.integral_comp_sub_div (f := G) hσ.ne', smul_eq_mul]
    have hk1 : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
    have ea : θs / sc k - 2 * ((k + 1 : ℕ) : ℝ) - R / sc k = 3 / 8 := by
      simp only [R]; rw [hk1]; field_simp; ring
    have eb : θs / sc k - 2 * ((k + 1 : ℕ) : ℝ) - L / sc k = 5 / 8 := by
      simp only [L]; rw [hk1]; field_simp; ring
    rw [ea, eb]
  have h4 := int_comb hM8
  unfold Pi
  have hgoal : (∫ t, F t) = ∫ t, gk h A K θs sc k t * (a / Zn (gt a K) *
      (1 / cosh ((θs + sc k * c - t) / sc k) * tp K (k + 1) ((θs + sc k * c - t) / sc k))) := rfl
  rw [← hgoal]
  have h5 : C1 * (sc k * (1 / 64)) ≤ C1 * (sc k * ∫ v in (3 / 8 : ℝ)..(5 / 8), G v) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hσ.le) hC1
  have h6 : a * A * hlo * sc k ^ 2 * exp (-(2 * k + 3)) * (441 / 262144) / Zn (gt a K) =
      C1 * (sc k * (1 / 64)) := by
    simp only [C1]; field_simp; ring
  rw [h6]
  linarith

omit hhi_le in
include hς hA ha hh0 in
lemma Z0_nonneg (y : ℝ) : 0 ≤ Z0 h A K θs a sc k y := by
  have hZ : 0 < Zn (gt a K) := Zn_pos gt_cont (gt_nonneg ha) (gt_le ha)
  apply integral_nonneg
  intro t
  have := Wk_nonneg (K := K) (θs := θs) hς hA k t
  have := hh0 t
  have := sech_pos ((y - t) / sc k)
  unfold gk
  positivity

include hς hA ha hhc hh0 hhi_le in
lemma Z0_le (y : ℝ) (hy : |y - θs| ≤ sc k / 8) :
    Z0 h A K θs a sc k y ≤ hhi * (A * sc k) * (2 * exp (-(2 * k + 2)) / Zn (gt a K)) * sc k := by
  have hσ := hς k
  have hZ : 0 < Zn (gt a K) := Zn_pos gt_cont (gt_nonneg ha) (gt_le ha)
  have hc1 : Continuous (fun t => 1 / cosh ((y - t) / sc k) / Zn (gt a K)) := by
    have : Continuous (fun t => (y - t) / sc k) := (continuous_const.sub continuous_id).div_const _
    exact (continuous_const.div (continuous_cosh.comp this) (fun t => (cosh_pos _).ne')).div_const _
  have hb := gk_ind (K := K) hς hA hh0 hhi_le (2 * exp (-(2 * k + 2)) / Zn (gt a K))
    (by positivity) (fun t => 1 / cosh ((y - t) / sc k) / Zn (gt a K)) (fun t hW => by
      have hmem := e_mem hς hW hy
      rw [abs_of_nonneg (div_nonneg (sech_pos _).le hZ.le)]
      apply div_le_div_of_nonneg_right _ hZ.le
      refine (sech_le _).trans ?_
      have hk1 : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
      rw [hk1] at hmem
      have : 2 * k + 2 ≤ |(y - t) / sc k| := le_trans (by linarith [hmem.1]) (le_abs_self _)
      have := exp_le_exp.2 (show -|(y - t) / sc k| ≤ -(2 * k + 2) by linarith)
      linarith)
  have := int_le_of_ind ((gk_cont hς hhc).mul hc1) (by nlinarith) hb
  unfold Z0
  refine this.trans (le_of_eq ?_)
  ring

include hς hA ha hhc hh0 hhi_le in
lemma Z0_var (y y' : ℝ) (hy : |y - θs| ≤ sc k / 8) (hy' : |y' - θs| ≤ sc k / 8) (hyy : y ≤ y') :
    |Z0 h A K θs a sc k y' - Z0 h A K θs a sc k y| ≤
      hhi * (A * sc k) * (2 * exp (-(2 * k + 2)) * ((y' - y) / sc k) / Zn (gt a K)) * sc k := by
  have hσ := hς k
  have hZ : 0 < Zn (gt a K) := Zn_pos gt_cont (gt_nonneg ha) (gt_le ha)
  have hcy : ∀ z : ℝ, Continuous (fun t => 1 / cosh ((z - t) / sc k) / Zn (gt a K)) := by
    intro z
    have : Continuous (fun t => (z - t) / sc k) := (continuous_const.sub continuous_id).div_const _
    exact (continuous_const.div (continuous_cosh.comp this) (fun t => (cosh_pos _).ne')).div_const _
  have hd : Z0 h A K θs a sc k y' - Z0 h A K θs a sc k y = ∫ t, gk h A K θs sc k t *
      (1 / cosh ((y' - t) / sc k) / Zn (gt a K) - 1 / cosh ((y - t) / sc k) / Zn (gt a K)) := by
    unfold Z0
    rw [← integral_sub (gkw_int hς hA hhc hh0 hhi_le _ (hcy y') _ (one_div_pos.2 hZ).le
      (fun t => sech_div_le hZ _)) (gkw_int hς hA hhc hh0 hhi_le _ (hcy y) _ (one_div_pos.2 hZ).le
      (fun t => sech_div_le hZ _))]
    congr 1; funext t; ring
  have hC : 0 ≤ 2 * exp (-(2 * k + 2)) * ((y' - y) / sc k) / Zn (gt a K) := by
    have : 0 ≤ (y' - y) / sc k := div_nonneg (by linarith) hσ.le
    positivity
  have hb := gk_ind (K := K) hς hA hh0 hhi_le _ hC
    (fun t => 1 / cosh ((y' - t) / sc k) / Zn (gt a K) - 1 / cosh ((y - t) / sc k) / Zn (gt a K))
    (fun t hW => by
      have hm := e_mem hς hW hy
      have hm' := e_mem hς hW hy'
      have hk1 : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
      rw [hk1] at hm hm'
      have hle : (y - t) / sc k ≤ (y' - t) / sc k := div_le_div_of_nonneg_right (by linarith) hσ.le
      have hl := sech_lip (E := 2 * k + 2) (by positivity) (by linarith [hm.1]) hle
      rw [show 1 / cosh ((y' - t) / sc k) / Zn (gt a K) - 1 / cosh ((y - t) / sc k) / Zn (gt a K) =
        (1 / cosh ((y' - t) / sc k) - 1 / cosh ((y - t) / sc k)) / Zn (gt a K) by ring,
        abs_div, abs_of_pos hZ]
      apply div_le_div_of_nonneg_right _ hZ.le
      refine hl.trans (le_of_eq ?_)
      rw [show (y' - t) / sc k - (y - t) / sc k = (y' - y) / sc k by ring])
  rw [hd]
  exact int_abs_le_of_ind ((gk_cont hς hhc).mul ((hcy y').sub (hcy y))) (by nlinarith) hb |>.trans
    (le_of_eq (by ring))

end hyps

end wig

end

end ReputationExit.CF


/-! # FA4: the scaled sech bump `f_s(x) = sech((x - 3/4)/s)` -/

namespace ReputationExit.FA

open MeasureTheory Set Filter Topology Real ReputationExit.CF ReputationExit.QS ReputationExit.FX

noncomputable section

/-- The scaled sech bump centred at `3/4`. -/
def fs (s x : ℝ) : ℝ := 1 / cosh ((x - 3 / 4) / s)

/-- Its derivative. -/
def fs' (s x : ℝ) : ℝ := -(sinh ((x - 3 / 4) / s) / cosh ((x - 3 / 4) / s) ^ 2) / s

/-- Its second derivative. -/
def fs'' (s x : ℝ) : ℝ :=
  -((cosh ((x - 3 / 4) / s) ^ 2 - 2 * sinh ((x - 3 / 4) / s) ^ 2) / cosh ((x - 3 / 4) / s) ^ 3) / s ^ 2

variable {s : ℝ}

lemma fs_pos (x : ℝ) : 0 < fs s x := sech_pos _

lemma fs_le_one (x : ℝ) : fs s x ≤ 1 := by
  unfold fs; rw [div_le_one (cosh_pos _)]; exact one_le_cosh _

lemma fs_cont : Continuous (fs s) := by
  unfold fs
  exact continuous_const.div (continuous_cosh.comp ((continuous_id.sub continuous_const).div_const _))
    fun x => (cosh_pos _).ne'

lemma fs_symm (x : ℝ) : fs s (3 / 4 + x) = fs s (3 / 4 - x) := by
  unfold fs
  rw [show (3 / 4 - x - 3 / 4) / s = -((3 / 4 + x - 3 / 4) / s) by ring, cosh_neg]

lemma abs_y (hs : 0 < s) (x : ℝ) : |(x - 3 / 4) / s| = 1 / s * |x - 3 / 4| := by
  rw [abs_div, abs_of_pos hs]; ring

lemma fs_le (hs : 0 < s) (x : ℝ) : fs s x ≤ 2 * exp (-(1 / s * |x - 3 / 4|)) := by
  unfold fs; rw [← abs_y hs]; exact sech_le _

lemma fs_ge (hs : 0 < s) (x : ℝ) : exp (-(1 / s * |x - 3 / 4|)) ≤ fs s x := by
  unfold fs; rw [← abs_y hs]; exact sech_ge _

lemma fs_hasDerivAt (hs : 0 < s) (x : ℝ) : HasDerivAt (fs s) (fs' s x) x := by
  have h1 : HasDerivAt (fun x => (x - 3 / 4) / s) (1 / s) x := by
    have := ((hasDerivAt_id x).sub_const (3 / 4 : ℝ)).div_const s
    simpa using this
  have h2 := HasDerivAt.comp x (sech_hasDerivAt ((x - 3 / 4) / s)) h1
  unfold fs fs'
  exact h2.congr_deriv (by ring)

lemma g_hasDerivAt (y : ℝ) : HasDerivAt (fun y => sinh y / cosh y ^ 2)
    ((cosh y ^ 2 - 2 * sinh y ^ 2) / cosh y ^ 3) y := by
  have hc := cosh_pos y
  have h := (hasDerivAt_sinh y).div ((hasDerivAt_cosh y).pow 2) (pow_pos hc 2).ne'
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma fs'_hasDerivAt (hs : 0 < s) (x : ℝ) : HasDerivAt (fs' s) (fs'' s x) x := by
  have h1 : HasDerivAt (fun x => (x - 3 / 4) / s) (1 / s) x := by
    have := ((hasDerivAt_id x).sub_const (3 / 4 : ℝ)).div_const s
    simpa using this
  have h2 := (HasDerivAt.comp x (g_hasDerivAt ((x - 3 / 4) / s)) h1).neg.div_const s
  unfold fs' fs''
  exact h2.congr_deriv (by field_simp)

lemma fs'_bound (hs : 0 < s) (x : ℝ) : |fs' s x| ≤ fs s x / s := by
  unfold fs' fs
  set y := (x - 3 / 4) / s
  have hc := cosh_pos y
  have h := abs_sinh_le_cosh y
  rw [abs_div, abs_neg, abs_of_pos hs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < cosh y ^ 2)]
  apply div_le_div_of_nonneg_right _ hs.le
  rw [div_le_div_iff₀ (by positivity) hc]
  nlinarith

lemma fs''_bound (hs : 0 < s) (x : ℝ) : |fs'' s x| ≤ fs s x / s ^ 2 := by
  unfold fs'' fs
  set y := (x - 3 / 4) / s
  have hc := cosh_pos y
  have hcs := cosh_sq y
  have h1 := one_le_cosh y
  rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2), abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < cosh y ^ 3)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_div_iff₀ (by positivity) hc]
  have : |cosh y ^ 2 - 2 * sinh y ^ 2| ≤ cosh y ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (sinh y)]
  have hc3 : cosh y ^ 3 = cosh y ^ 2 * cosh y := by ring
  rw [hc3]
  nlinarith [sq_nonneg (cosh y)]

lemma fs'_le (hs : 0 < s) (x : ℝ) : |fs' s x| ≤ 1 / s :=
  (fs'_bound hs x).trans (div_le_div_of_nonneg_right (fs_le_one x) hs.le)

/-! ## Integrals -/

lemma fs_int (hs : 0 < s) : Integrable (fs s) := by
  obtain ⟨hi, -⟩ := two_sided_exp (b := 1 / s) (by positivity) (3 / 4) 2
  refine hi.mono' fs_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (fs_pos x)]; exact fs_le hs x

lemma fs_int_le (hs : 0 < s) : ∫ x, fs s x ≤ 4 * s := by
  obtain ⟨hi, hv⟩ := two_sided_exp (b := 1 / s) (by positivity) (3 / 4) 2
  have := integral_mono (fs_int hs) hi (fun x => fs_le hs x)
  rw [hv] at this; field_simp at this ⊢; linarith

lemma fs_int_ge (hs : 0 < s) : 2 * s ≤ ∫ x, fs s x := by
  obtain ⟨hi, hv⟩ := two_sided_exp (b := 1 / s) (by positivity) (3 / 4) 1
  have := integral_mono hi (fs_int hs) (fun x => by simpa using fs_ge hs x)
  rw [hv] at this; field_simp at this ⊢; linarith

lemma sq_exp_le (hs : 0 < s) (x : ℝ) :
    (x - 3 / 4) ^ 2 * exp (-(1 / s * |x - 3 / 4|)) ≤ 8 * s ^ 2 * exp (-(1 / (2 * s) * |x - 3 / 4|)) := by
  set u := 1 / (2 * s) * |x - 3 / 4| with hu
  have hu0 : 0 ≤ u := by positivity
  have hq := quadratic_le_exp_of_nonneg hu0
  have hsq : (x - 3 / 4) ^ 2 = 4 * s ^ 2 * u ^ 2 := by
    have : |x - 3 / 4| = 2 * s * u := by rw [hu]; field_simp
    rw [← sq_abs, this]; ring
  have he : exp (-(1 / s * |x - 3 / 4|)) = exp (-u) * exp (-u) := by
    rw [← exp_add]; congr 1; rw [hu]; field_simp; ring
  rw [hsq, he]
  have h1 : u ^ 2 * exp (-u) ≤ 2 := by
    rw [exp_neg]
    rw [mul_inv_le_iff₀ (exp_pos u)]
    nlinarith
  have h2 := exp_pos (-u)
  calc 4 * s ^ 2 * u ^ 2 * (exp (-u) * exp (-u)) = 4 * s ^ 2 * (u ^ 2 * exp (-u)) * exp (-u) := by ring
    _ ≤ 4 * s ^ 2 * 2 * exp (-u) := by
        apply mul_le_mul_of_nonneg_right _ h2.le
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 8 * s ^ 2 * exp (-u) := by ring

lemma fsq_le (hs : 0 < s) (x : ℝ) :
    (x - 3 / 4) ^ 2 * fs s x ≤ 16 * s ^ 2 * exp (-(1 / (2 * s) * |x - 3 / 4|)) := by
  have h1 := fs_le hs x
  have h2 := sq_exp_le hs x
  calc (x - 3 / 4) ^ 2 * fs s x ≤ (x - 3 / 4) ^ 2 * (2 * exp (-(1 / s * |x - 3 / 4|))) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = 2 * ((x - 3 / 4) ^ 2 * exp (-(1 / s * |x - 3 / 4|))) := by ring
    _ ≤ 2 * (8 * s ^ 2 * exp (-(1 / (2 * s) * |x - 3 / 4|))) := by linarith
    _ = 16 * s ^ 2 * exp (-(1 / (2 * s) * |x - 3 / 4|)) := by ring

lemma fsq_int (hs : 0 < s) : Integrable (fun x => (x - 3 / 4) ^ 2 * fs s x) := by
  obtain ⟨hi, -⟩ := two_sided_exp (b := 1 / (2 * s)) (by positivity) (3 / 4) (16 * s ^ 2)
  refine hi.mono' ((continuous_id.sub continuous_const).pow 2 |>.mul fs_cont).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (fs_pos x).le)]
  exact fsq_le hs x

lemma fsq_int_le (hs : 0 < s) : ∫ x, (x - 3 / 4) ^ 2 * fs s x ≤ 64 * s ^ 3 := by
  obtain ⟨hi, hv⟩ := two_sided_exp (b := 1 / (2 * s)) (by positivity) (3 / 4) (16 * s ^ 2)
  have := integral_mono (fsq_int hs) hi (fun x => fsq_le hs x)
  have e : 2 * (16 * s ^ 2) / (1 / (2 * s)) = 64 * s ^ 3 := by field_simp; ring
  rw [hv, e] at this; exact this

lemma fsq_int_ge (hs : 0 < s) : s ^ 3 * exp (-2) ≤ ∫ x, (x - 3 / 4) ^ 2 * fs s x := by
  have hnn : ∀ x, 0 ≤ (x - 3 / 4) ^ 2 * fs s x := fun x => mul_nonneg (sq_nonneg _) (fs_pos x).le
  have h1 := setIntegral_le_integral (s := Icc (3 / 4 + s) (3 / 4 + 2 * s)) (fsq_int hs)
    (Eventually.of_forall hnn)
  have h2 : ∀ x ∈ Icc (3 / 4 + s) (3 / 4 + 2 * s), s ^ 2 * exp (-2) ≤ (x - 3 / 4) ^ 2 * fs s x := by
    intro x hx
    have hx1 : s ≤ x - 3 / 4 := by linarith [hx.1]
    have hx2 : x - 3 / 4 ≤ 2 * s := by linarith [hx.2]
    have he : exp (-2) ≤ fs s x := by
      refine le_trans ?_ (fs_ge hs x)
      apply exp_le_exp.2
      rw [abs_of_nonneg (by linarith)]
      rw [neg_le_neg_iff, div_mul_eq_mul_div, one_mul, div_le_iff₀ hs]; linarith
    have : s ^ 2 ≤ (x - 3 / 4) ^ 2 := by nlinarith
    exact mul_le_mul this he (exp_pos _).le (sq_nonneg _)
  have h3 := setIntegral_mono_on (integrableOn_const (C := s ^ 2 * exp (-2)) (μ := volume)
      (s := Icc (3 / 4 + s) (3 / 4 + 2 * s)) (by simp)) (fsq_int hs).integrableOn measurableSet_Icc h2
  rw [setIntegral_const] at h3
  simp only [Real.volume_real_Icc, smul_eq_mul] at h3
  rw [max_eq_left (by linarith)] at h3
  have : (3 / 4 + 2 * s - (3 / 4 + s)) * (s ^ 2 * exp (-2)) = s ^ 3 * exp (-2) := by ring
  linarith

/-- Lower tail of the bump. -/
lemma fs_tail_le (hs : 0 < s) {d : ℝ} (hd : 0 ≤ d) :
    ∫ x in Iio (3 / 4 - d), fs s x ≤ 2 * s * exp (-(d / s)) := by
  rw [← integral_Iic_eq_integral_Iio]
  have hb : ∀ x ∈ Iic (3 / 4 - d), fs s x ≤ 2 * exp (-(d / s)) * exp (1 / s * (x - (3 / 4 - d))) := by
    intro x hx
    refine (fs_le hs x).trans (le_of_eq ?_)
    have : x ≤ 3 / 4 := by linarith [mem_Iic.1 hx]
    rw [abs_of_nonpos (by linarith), mul_assoc, ← exp_add]
    congr 1; field_simp; ring
  have := setIntegral_mono_on (fs_int hs).integrableOn
    (exp_tail_Iic_int (a := 1 / s) (by positivity) (3 / 4 - d) (2 * exp (-(d / s)))) measurableSet_Iic hb
  rw [exp_tail_Iic (by positivity)] at this
  have e : 2 * exp (-(d / s)) / (1 / s) = 2 * s * exp (-(d / s)) := by field_simp
  linarith

lemma fs_tail_ge (hs : 0 < s) {d : ℝ} (hd : 0 ≤ d) :
    s * exp (-(d / s)) ≤ ∫ x in Iio (3 / 4 - d), fs s x := by
  rw [← integral_Iic_eq_integral_Iio]
  have hb : ∀ x ∈ Iic (3 / 4 - d), exp (-(d / s)) * exp (1 / s * (x - (3 / 4 - d))) ≤ fs s x := by
    intro x hx
    refine le_trans (le_of_eq ?_) (fs_ge hs x)
    have : x ≤ 3 / 4 := by linarith [mem_Iic.1 hx]
    rw [abs_of_nonpos (by linarith), ← exp_add]
    congr 1; field_simp; ring
  have := setIntegral_mono_on
    (exp_tail_Iic_int (a := 1 / s) (by positivity) (3 / 4 - d) (exp (-(d / s))))
    (fs_int hs).integrableOn measurableSet_Iic hb
  rw [exp_tail_Iic (by positivity)] at this
  have e : exp (-(d / s)) / (1 / s) = s * exp (-(d / s)) := by field_simp
  linarith

end

end ReputationExit.FA


/-! # Lipschitz bound for the derivative of the comb packet -/

namespace ReputationExit.QA

open ReputationExit.CN ReputationExit.PB Real

noncomputable section

/-- `f` is `L`-Lipschitz (as an explicit inequality). -/
def Lip (f : ℝ → ℝ) (L : ℝ) : Prop := ∀ a b, |f a - f b| ≤ L * |a - b|

lemma lip_add {f g : ℝ → ℝ} {Lf Lg : ℝ} (hf : Lip f Lf) (hg : Lip g Lg) :
    Lip (fun x => f x + g x) (Lf + Lg) := by
  intro a b
  calc |f a + g a - (f b + g b)| = |(f a - f b) + (g a - g b)| := by ring_nf
    _ ≤ |f a - f b| + |g a - g b| := abs_add_le _ _
    _ ≤ Lf * |a - b| + Lg * |a - b| := add_le_add (hf a b) (hg a b)
    _ = (Lf + Lg) * |a - b| := by ring

lemma lip_mul {f g : ℝ → ℝ} {Lf Lg Bf Bg : ℝ} (hf : Lip f Lf) (hg : Lip g Lg)
    (hfb : ∀ x, |f x| ≤ Bf) (hgb : ∀ x, |g x| ≤ Bg) (hLf : 0 ≤ Lf) :
    Lip (fun x => f x * g x) (Lf * Bg + Bf * Lg) := by
  intro a b
  have hBf : 0 ≤ Bf := le_trans (abs_nonneg _) (hfb 0)
  have h1 : |f a - f b| * |g a| ≤ Lf * |a - b| * Bg :=
    mul_le_mul (hf a b) (hgb a) (abs_nonneg _) (by positivity)
  have h2 : |f b| * |g a - g b| ≤ Bf * (Lg * |a - b|) :=
    mul_le_mul (hfb b) (hg a b) (abs_nonneg _) hBf
  calc |f a * g a - f b * g b| = |(f a - f b) * g a + f b * (g a - g b)| := by ring_nf
    _ ≤ |(f a - f b) * g a| + |f b * (g a - g b)| := abs_add_le _ _
    _ = |f a - f b| * |g a| + |f b| * |g a - g b| := by rw [abs_mul, abs_mul]
    _ ≤ Lf * |a - b| * Bg + Bf * (Lg * |a - b|) := add_le_add h1 h2
    _ = (Lf * Bg + Bf * Lg) * |a - b| := by ring

lemma lip_const_mul {f : ℝ → ℝ} {L : ℝ} (hf : Lip f L) (c : ℝ) :
    Lip (fun x => c * f x) (|c| * L) := by
  intro a b
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf a b) (abs_nonneg c)

lemma lip_comp_affine {f : ℝ → ℝ} {L : ℝ} (hf : Lip f L) (hL : 0 ≤ L) (c d : ℝ) :
    Lip (fun x => f (c * x + d)) (L * |c|) := by
  intro a b
  have := hf (c * a + d) (c * b + d)
  have e : c * a + d - (c * b + d) = c * (a - b) := by ring
  rw [e, abs_mul] at this
  calc _ ≤ L * (|c| * |a - b|) := this
    _ = L * |c| * |a - b| := by ring

lemma lip_mono {f : ℝ → ℝ} {L L' : ℝ} (hf : Lip f L) (hL : L ≤ L') : Lip f L' := fun a b =>
  (hf a b).trans (mul_le_mul_of_nonneg_right hL (abs_nonneg _))

/-! ## Elementary pieces -/

/-- Clamp to `[-1, 1]`. -/
def cl (u : ℝ) : ℝ := max (-1) (min u 1)

/-- `max (1 - u²) 0` written with a clamp. -/
def gg (u : ℝ) : ℝ := 1 - min (|u|) 1 ^ 2

lemma lip_cl : Lip cl 1 := by
  intro a b
  unfold cl
  calc |max (-1) (min a 1) - max (-1) (min b 1)| ≤ |min a 1 - min b 1| := by
        have := abs_max_sub_max_le_abs (min a 1) (min b 1) (-1)
        rwa [max_comm (min a 1), max_comm (min b 1)] at this
    _ ≤ |a - b| := by
        have := abs_min_sub_min_le_max a 1 b 1
        simpa using this
    _ = 1 * |a - b| := by ring

lemma cl_bound (u : ℝ) : |cl u| ≤ 1 := by
  unfold cl; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

lemma lip_minabs : Lip (fun u => min (|u|) 1) 1 := by
  intro a b
  calc |min (|a|) 1 - min (|b|) 1| ≤ |(|a|) - (|b|)| := by
        have := abs_min_sub_min_le_max (|a|) 1 (|b|) 1
        simpa using this
    _ ≤ |a - b| := abs_abs_sub_abs_le_abs_sub a b
    _ = 1 * |a - b| := by ring

lemma minabs_bound (u : ℝ) : |min (|u|) 1| ≤ 1 := by
  rw [abs_of_nonneg (le_min (abs_nonneg u) zero_le_one)]; exact min_le_right _ _

lemma lip_gg : Lip gg 2 := by
  have h := lip_mul lip_minabs lip_minabs minabs_bound minabs_bound zero_le_one
  intro a b
  have := h a b
  unfold gg
  calc |1 - min (|a|) 1 ^ 2 - (1 - min (|b|) 1 ^ 2)| = |min (|a|) 1 * min (|a|) 1 - min (|b|) 1 * min (|b|) 1| := by
        rw [← abs_neg]; ring_nf
    _ ≤ (1 * 1 + 1 * 1) * |a - b| := this
    _ = 2 * |a - b| := by ring

lemma gg_bound (u : ℝ) : |gg u| ≤ 1 := by
  unfold gg
  have h0 : 0 ≤ min (|u|) 1 := le_min (abs_nonneg u) zero_le_one
  have h1 : min (|u|) 1 ≤ 1 := min_le_right _ _
  rw [abs_le]; constructor <;> nlinarith

lemma gg_eq (u : ℝ) : gg u = max (1 - u ^ 2) 0 := by
  unfold gg
  rcases le_or_gt (|u|) 1 with h | h
  · rw [min_eq_left h, sq_abs, max_eq_left]; nlinarith [abs_le.1 h, sq_abs u]
  · rw [min_eq_right h.le, max_eq_right]; · ring
    have : 1 < u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
    linarith

lemma F_eq (u : ℝ) : u * max (1 - u ^ 2) 0 = cl u * gg u := by
  rw [gg_eq]
  rcases le_or_gt (|u|) 1 with h | h
  · have h' := abs_le.1 h
    unfold cl; rw [min_eq_left h'.2, max_eq_right h'.1]
  · rw [max_eq_right]; · ring
    have : 1 < u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
    linarith

/-- `env'` is `192`-Lipschitz. -/
lemma lip_env' : Lip env' 192 := by
  have hF : Lip (fun u => cl u * gg u) (1 * 1 + 1 * 2) :=
    lip_mul lip_cl lip_gg cl_bound gg_bound zero_le_one
  have hF2 := lip_comp_affine hF (by norm_num) 4 (-2)
  have hF3 := lip_const_mul hF2 (-16)
  intro a b
  have := hF3 a b
  have e : ∀ x, env' x = -16 * (cl (4 * x + -2) * gg (4 * x + -2)) := by
    intro x
    rw [← F_eq]; unfold env'
    have : 4 * x + -2 = 4 * (x - 1 / 2) := by ring
    rw [this]; ring
  rw [e a, e b]
  calc _ ≤ |(-16 : ℝ)| * ((1 * 1 + 1 * 2) * |(4 : ℝ)|) * |a - b| := this
    _ = 192 * |a - b| := by norm_num

/-- `env` is `16`-Lipschitz. -/
lemma lip_env : Lip env 16 := by
  have hG : Lip (fun u => gg u * gg u) (2 * 1 + 1 * 2) :=
    lip_mul lip_gg lip_gg gg_bound gg_bound (by norm_num)
  have hG2 := lip_comp_affine hG (by norm_num) 4 (-2)
  intro a b
  have := hG2 a b
  have e : ∀ x, env x = gg (4 * x + -2) * gg (4 * x + -2) := by
    intro x
    unfold env phi psi
    rw [gg_eq]
    have : 4 * x + -2 = 4 * (x - 1 / 2) := by ring
    rw [this]; ring
  rw [e a, e b]
  calc _ ≤ (2 * 1 + 1 * 2) * |(4 : ℝ)| * |a - b| := this
    _ = 16 * |a - b| := by norm_num

/-- `y ↦ max (cos 2πy) 0` is `2π`-Lipschitz. -/
lemma lip_mc : Lip (fun y => max (cos (2 * π * y)) 0) (2 * π) := by
  intro a b
  calc |max (cos (2 * π * a)) 0 - max (cos (2 * π * b)) 0| ≤ |cos (2 * π * a) - cos (2 * π * b)| :=
        abs_max_sub_max_le_abs _ _ _
    _ ≤ |2 * π * a - 2 * π * b| := abs_cos_sub_cos_le _ _
    _ = 2 * π * |a - b| := by rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]

lemma mc_bound (y : ℝ) : |max (cos (2 * π * y)) 0| ≤ 1 := by
  rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (cos_le_one _) zero_le_one

lemma lip_sn : Lip (fun y => sin (2 * π * y)) (2 * π) := by
  intro a b
  calc |sin (2 * π * a) - sin (2 * π * b)| ≤ |2 * π * a - 2 * π * b| := abs_sin_sub_sin_le _ _
    _ = 2 * π * |a - b| := by rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]

/-- `Bc` is `4π`-Lipschitz. -/
lemma lip_Bc : Lip Bc (4 * π) := by
  have h := lip_mul lip_mc lip_mc mc_bound mc_bound (by positivity)
  intro a b
  have := h a b
  unfold Bc psi
  calc _ = |max (cos (2 * π * a)) 0 * max (cos (2 * π * a)) 0 -
          max (cos (2 * π * b)) 0 * max (cos (2 * π * b)) 0| := by ring_nf
    _ ≤ (2 * π * 1 + 1 * (2 * π)) * |a - b| := this
    _ = 4 * π * |a - b| := by ring

/-- `Bc'` is `16π²`-Lipschitz. -/
lemma lip_Bc' : Lip Bc' (16 * π ^ 2) := by
  have h := lip_mul lip_mc lip_sn mc_bound (fun y => abs_sin_le_one _) (by positivity)
  have h2 := lip_const_mul h (-(4 * π))
  intro a b
  have := h2 a b
  have e : ∀ y, Bc' y = -(4 * π) * (max (cos (2 * π * y)) 0 * sin (2 * π * y)) := by
    intro y; unfold Bc'; ring
  rw [e a, e b]
  calc _ ≤ |-(4 * π)| * (2 * π * 1 + 1 * (2 * π)) * |a - b| := this
    _ = 16 * π ^ 2 * |a - b| := by
        rw [abs_neg, abs_of_pos (by positivity)]; ring

/-- **`Pk'` is Lipschitz.** -/
lemma lip_Pk' (M : ℝ) : Lip (Pk' M) (192 + 128 * π * |M| + 16 * π ^ 2 * M ^ 2) := by
  have hBM : Lip (fun x => Bc (M * x)) (4 * π * |M|) := by
    have := lip_comp_affine lip_Bc (by positivity) M 0
    simpa using this
  have hBM' : Lip (fun x => Bc' (M * x) * M) (16 * π ^ 2 * |M| * |M|) := by
    have h1 := lip_comp_affine lip_Bc' (by positivity) M 0
    simp only [add_zero] at h1
    have h2 := lip_const_mul h1 M
    intro a b
    have := h2 a b
    calc |Bc' (M * a) * M - Bc' (M * b) * M| = |M * Bc' (M * a) - M * Bc' (M * b)| := by ring_nf
      _ ≤ |M| * (16 * π ^ 2 * |M|) * |a - b| := this
      _ = 16 * π ^ 2 * |M| * |M| * |a - b| := by ring
  have hBb : ∀ x, |Bc (M * x)| ≤ 1 := fun x => by
    rw [abs_of_nonneg (Bc_nonneg _)]; exact Bc_le_one _
  have hB'b : ∀ x, |Bc' (M * x) * M| ≤ 4 * π * |M| := fun x => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (Bc'_bound _) (abs_nonneg _)
  have henvb : ∀ x, |env x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (env_nonneg x)]; exact env_le_one x
  have t1 := lip_mul lip_env' hBM env'_bound hBb (by norm_num)
  have t2 := lip_mul lip_env hBM' henvb hB'b (by norm_num)
  have := lip_add t1 t2
  apply lip_mono this
  have : |M| * |M| = M ^ 2 := by rw [← abs_mul, ← sq, abs_of_nonneg (sq_nonneg M)]
  nlinarith [abs_nonneg M, pi_pos]

end

end ReputationExit.QA


/-! # Splitting the log-derivative of the comb prior into low and high wiggles -/

namespace ReputationExit.QA

open ReputationExit.CN ReputationExit.CW MeasureTheory Set Filter Topology Real

noncomputable section

/-- The wiggles of index `< n` (with mirror images). -/
def lowW (A K θs mu : ℝ) (sc : ℕ → ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (Wk A K θs sc k θ + Wk A K θs sc k (2 * mu - θ))

/-- Its derivative. -/
def lowW' (A K θs mu : ℝ) (sc : ℕ → ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (Wk' A K θs sc k θ - Wk' A K θs sc k (2 * mu - θ))

/-- Dominating function for the slopes of the wiggles of index `≥ n`. -/
def gWn (A K θs : ℝ) (sc : ℕ → ℝ) (n : ℕ) (θ : ℝ) : ℝ := ∑' k, |Wk' A K θs sc (k + n) θ|

/-- The high part of the log-derivative of `1 + Wt`. -/
def s2 (A K θs mu : ℝ) (sc : ℕ → ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  Wt' A K θs mu sc θ / (1 + Wt A K θs mu sc θ) - lowW' A K θs mu sc n θ / (1 + lowW A K θs mu sc n θ)

lemma abs_div_one_add_le (x y : ℝ) (hy : 0 ≤ y) : |x / (1 + y)| ≤ |x| := by
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + y)]
  exact div_le_self (abs_nonneg x) (by linarith)

section
variable {A K θs mu : ℝ} {sc : ℕ → ℝ}
  (hς : ∀ k, 0 < sc k) (hsep : ∀ k, sc (k + 1) * (2 * k + 5) ≤ sc k)
include hς

omit hsep in
lemma act_lt {k : ℕ} {θ : ℝ} (h : Act θs sc k θ) : θ < θs := by
  have := hς k
  have : 0 < sc k * (2 * k + 2) := by positivity
  unfold Act at h; linarith [h.1]

omit hsep in
lemma no_mirror (hθ : θs ≤ mu) {k : ℕ} {θ : ℝ} (h : Act θs sc k θ) (j : ℕ) :
    ¬ Act θs sc j (2 * mu - θ) := by
  intro hj
  have h1 := act_lt hς h
  have h2 := act_lt hς hj
  linarith

include hsep

lemma gWn_summable (n : ℕ) (θ : ℝ) : Summable (fun k => |Wk' A K θs sc (k + n) θ|) := by
  by_cases h : ∃ k, Act θs sc k θ
  · obtain ⟨k, hk⟩ := h
    refine summable_of_ne_finset_zero (s := {k - n}) fun j hj => ?_
    have hne : ¬ Act θs sc (j + n) θ := by
      intro ha
      have := act_unique hς hsep ha hk
      apply Finset.mem_singleton.not.1 hj; omega
    rw [Wk'_zero hς hne, abs_zero]
  · push_neg at h
    refine summable_of_ne_finset_zero (s := ∅) fun j _ => ?_
    rw [Wk'_zero hς (h _), abs_zero]

lemma term_le_gWn {n k : ℕ} (hk : n ≤ k) (θ : ℝ) :
    |Wk' A K θs sc k θ| ≤ gWn A K θs sc n θ := by
  unfold gWn
  have := (gWn_summable (A := A) (K := K) (θs := θs) hς hsep n θ).le_tsum (k - n) (fun j _ => abs_nonneg _)
  rwa [Nat.sub_add_cancel hk] at this

lemma gWn_nonneg (n : ℕ) (θ : ℝ) : 0 ≤ gWn A K θs sc n θ :=
  tsum_nonneg fun _ => abs_nonneg _

/-- At a point of the window `k`, the low part keeps the wiggle iff `k < n`. -/
lemma low_act (hθ : θs ≤ mu) {k : ℕ} {θ : ℝ} (hk : Act θs sc k θ) (n : ℕ) :
    lowW A K θs mu sc n θ = (if k < n then Wk A K θs sc k θ else 0) ∧
      lowW' A K θs mu sc n θ = (if k < n then Wk' A K θs sc k θ else 0) := by
  have hz : ∀ j, j ≠ k → Wk A K θs sc j θ = 0 := fun j hj =>
    Wk_zero hς fun ha => hj (act_unique hς hsep ha hk)
  have hz' : ∀ j, j ≠ k → Wk' A K θs sc j θ = 0 := fun j hj =>
    Wk'_zero hς fun ha => hj (act_unique hς hsep ha hk)
  have hm : ∀ j, Wk A K θs sc j (2 * mu - θ) = 0 := fun j => Wk_zero hς (no_mirror hς hθ hk j)
  have hm' : ∀ j, Wk' A K θs sc j (2 * mu - θ) = 0 := fun j => Wk'_zero hς (no_mirror hς hθ hk j)
  unfold lowW lowW'
  by_cases hkn : k < n
  · rw [if_pos hkn, if_pos hkn]
    constructor
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hkn)
        (fun j _ hj => by rw [hz j hj, hm j]; ring), hm k, add_zero]
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hkn)
        (fun j _ hj => by rw [hz' j hj, hm' j]; ring), hm' k, sub_zero]
  · rw [if_neg hkn, if_neg hkn]
    have hne : ∀ j ∈ Finset.range n, j ≠ k := fun j hj h => hkn (h ▸ Finset.mem_range.1 hj)
    constructor
    · exact Finset.sum_eq_zero fun j hj => by rw [hz j (hne j hj), hm j]; ring
    · exact Finset.sum_eq_zero fun j hj => by rw [hz' j (hne j hj), hm' j]; ring

/-- At a point of the mirrored window `k`. -/
lemma low_act_mirror (hθ : θs ≤ mu) {k : ℕ} {θ : ℝ} (hk : Act θs sc k (2 * mu - θ)) (n : ℕ) :
    lowW A K θs mu sc n θ = (if k < n then Wk A K θs sc k (2 * mu - θ) else 0) ∧
      lowW' A K θs mu sc n θ = (if k < n then -Wk' A K θs sc k (2 * mu - θ) else 0) := by
  have hnθ : ∀ j, ¬ Act θs sc j θ := fun j => by
    have := no_mirror hς hθ hk j
    rwa [show 2 * mu - (2 * mu - θ) = θ by ring] at this
  have hz : ∀ j, j ≠ k → Wk A K θs sc j (2 * mu - θ) = 0 := fun j hj =>
    Wk_zero hς fun ha => hj (act_unique hς hsep ha hk)
  have hz' : ∀ j, j ≠ k → Wk' A K θs sc j (2 * mu - θ) = 0 := fun j hj =>
    Wk'_zero hς fun ha => hj (act_unique hς hsep ha hk)
  have hm : ∀ j, Wk A K θs sc j θ = 0 := fun j => Wk_zero hς (hnθ j)
  have hm' : ∀ j, Wk' A K θs sc j θ = 0 := fun j => Wk'_zero hς (hnθ j)
  unfold lowW lowW'
  by_cases hkn : k < n
  · rw [if_pos hkn, if_pos hkn]
    constructor
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hkn)
        (fun j _ hj => by rw [hz j hj, hm j]; ring), hm k, zero_add]
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hkn)
        (fun j _ hj => by rw [hz' j hj, hm' j]; ring), hm' k, zero_sub]
  · rw [if_neg hkn, if_neg hkn]
    have hne : ∀ j ∈ Finset.range n, j ≠ k := fun j hj h => hkn (h ▸ Finset.mem_range.1 hj)
    constructor
    · exact Finset.sum_eq_zero fun j hj => by rw [hz j (hne j hj), hm j]; ring
    · exact Finset.sum_eq_zero fun j hj => by rw [hz' j (hne j hj), hm' j]; ring

/-- **The high part is dominated by the slopes of the high wiggles.** -/
lemma s2_bound (hA : 0 ≤ A) (hθ : θs ≤ mu) (n : ℕ) (θ : ℝ) :
    |s2 A K θs mu sc n θ| ≤ gWn A K θs sc n θ + gWn A K θs sc n (2 * mu - θ) := by
  have h0 := gWn_nonneg (A := A) (K := K) (θs := θs) hς hsep n θ
  have h0' := gWn_nonneg (A := A) (K := K) (θs := θs) hς hsep n (2 * mu - θ)
  unfold s2 Wt Wt'
  by_cases h : ∃ k, Act θs sc k θ
  · obtain ⟨k, hk⟩ := h
    have hW := WW_eq (A := A) (K := K) hς hsep hk
    have hW' := WW'_eq (A := A) (K := K) hς hsep hk
    have hM := WW_zero (A := A) (K := K) hς hsep (no_mirror hς hθ hk)
    have hM' := WW'_zero (A := A) (K := K) hς hsep (no_mirror hς hθ hk)
    obtain ⟨hl, hl'⟩ := low_act (A := A) (K := K) hς hsep hθ hk n
    rw [hW, hW', hM, hM', hl, hl']
    by_cases hkn : k < n
    · rw [if_pos hkn, if_pos hkn]; simp; positivity
    · rw [if_neg hkn, if_neg hkn]
      simp only [add_zero, sub_zero, zero_div]
      calc |Wk' A K θs sc k θ / (1 + Wk A K θs sc k θ)| ≤ |Wk' A K θs sc k θ| :=
            abs_div_one_add_le _ _ (Wk_nonneg hς hA k θ)
        _ ≤ gWn A K θs sc n θ := term_le_gWn hς hsep (not_lt.1 hkn) θ
        _ ≤ _ := le_add_of_nonneg_right h0'
  by_cases h2 : ∃ k, Act θs sc k (2 * mu - θ)
  · obtain ⟨k, hk⟩ := h2
    push_neg at h
    have hW := WW_eq (A := A) (K := K) hς hsep hk
    have hW' := WW'_eq (A := A) (K := K) hς hsep hk
    have hM := WW_zero (A := A) (K := K) hς hsep h
    have hM' := WW'_zero (A := A) (K := K) hς hsep h
    obtain ⟨hl, hl'⟩ := low_act_mirror (A := A) (K := K) hς hsep hθ hk n
    rw [hW, hW', hM, hM', hl, hl']
    by_cases hkn : k < n
    · rw [if_pos hkn, if_pos hkn]; simp; positivity
    · rw [if_neg hkn, if_neg hkn]
      simp only [zero_add, zero_sub, add_zero, sub_zero, zero_div]
      calc |-Wk' A K θs sc k (2 * mu - θ) / (1 + Wk A K θs sc k (2 * mu - θ))|
          ≤ |-Wk' A K θs sc k (2 * mu - θ)| := abs_div_one_add_le _ _ (Wk_nonneg hς hA k _)
        _ = |Wk' A K θs sc k (2 * mu - θ)| := abs_neg _
        _ ≤ gWn A K θs sc n (2 * mu - θ) := term_le_gWn hς hsep (not_lt.1 hkn) _
        _ ≤ _ := le_add_of_nonneg_left h0
  · push_neg at h h2
    have hl : lowW A K θs mu sc n θ = 0 := Finset.sum_eq_zero fun j _ => by
      rw [Wk_zero hς (h j), Wk_zero hς (h2 j)]; ring
    have hl' : lowW' A K θs mu sc n θ = 0 := Finset.sum_eq_zero fun j _ => by
      rw [Wk'_zero hς (h j), Wk'_zero hς (h2 j)]; ring
    rw [WW_zero hς hsep h, WW'_zero hς hsep h, WW_zero hς hsep h2, WW'_zero hς hsep h2, hl, hl']
    simp; positivity

/-- Integrability and integral of the dominating function. -/
lemma gWn_int (hA : 0 ≤ A) (hK : 0 ≤ K) (n : ℕ)
    (hsum : Summable (fun k : ℕ => A * (16 + 4 * π * (K * exp (2 * ((k + n + 1 : ℕ) : ℝ)))) * sc (k + n))) :
    Integrable (gWn A K θs sc n) ∧
      ∫ θ, gWn A K θs sc n θ ≤
        ∑' k : ℕ, A * (16 + 4 * π * (K * exp (2 * ((k + n + 1 : ℕ) : ℝ)))) * sc (k + n) := by
  have hint : Summable (fun k => ∫ θ, |Wk' A K θs sc (k + n) θ|) :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun θ => abs_nonneg _)
      (fun k => (Wk'_int hς hA hK (k + n)).2) hsum
  obtain ⟨hi, he⟩ := int_tsum_nonneg (fun k θ => abs_nonneg _)
    (fun k => (Wk'_int (θs := θs) hς hA hK (k + n)).1) (gWn_summable hς hsep n) hint
  refine ⟨hi, ?_⟩
  unfold gWn; rw [he]
  exact hint.tsum_le_tsum (fun k => (Wk'_int hς hA hK (k + n)).2) hsum

end

end

end ReputationExit.QA


/-! # Single crossing for the comb prior at noise levels between the comb scales -/

namespace ReputationExit.QA

open ReputationExit.CN ReputationExit.CW MeasureTheory Set Filter Topology Real

noncomputable section

lemma lip_of_hasDerivAt {f f' : ℝ → ℝ} {L : ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hb : ∀ x, |f' x| ≤ L) : Lip f L := by
  intro a b
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => by rw [Real.norm_eq_abs]; exact hb x)
    convex_univ (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using this

lemma lip_sum {f : ℕ → ℝ → ℝ} {L : ℕ → ℝ} (hf : ∀ k, Lip (f k) (L k)) (n : ℕ) :
    Lip (fun x => ∑ k ∈ Finset.range n, f k x) (∑ k ∈ Finset.range n, L k) := by
  induction n with
  | zero => intro a b; simp
  | succ n ih =>
    have := lip_add ih (hf n)
    intro a b
    simp only [Finset.sum_range_succ]
    exact this a b

lemma lip_div_one_add {u v : ℝ → ℝ} {Lu Lv Bu : ℝ} (hu : Lip u Lu) (hv : Lip v Lv)
    (hub : ∀ x, |u x| ≤ Bu) (hv0 : ∀ x, 0 ≤ v x) (hLv : 0 ≤ Lv) :
    Lip (fun x => u x / (1 + v x)) (Lu + Bu * Lv) := by
  intro a b
  have ha := hv0 a
  have hb := hv0 b
  have hBu : 0 ≤ Bu := le_trans (abs_nonneg _) (hub a)
  have e : u a / (1 + v a) - u b / (1 + v b) =
      (u a - u b) / (1 + v a) + u b * ((v b - v a) / ((1 + v a) * (1 + v b))) := by
    field_simp; ring
  rw [e]
  have h1 : |(u a - u b) / (1 + v a)| ≤ Lu * |a - b| :=
    (abs_div_one_add_le _ _ ha).trans (hu a b)
  have h2 : |(v b - v a) / ((1 + v a) * (1 + v b))| ≤ Lv * |a - b| := by
    have hD : 0 < (1 + v a) * (1 + v b) := mul_pos (by linarith) (by linarith)
    rw [abs_div, abs_of_pos hD]
    have : |v b - v a| ≤ Lv * |a - b| := by rw [abs_sub_comm]; exact hv a b
    calc |v b - v a| / ((1 + v a) * (1 + v b)) ≤ |v b - v a| :=
          div_le_self (abs_nonneg _) (by nlinarith)
      _ ≤ _ := this
  calc _ ≤ |(u a - u b) / (1 + v a)| + |u b * ((v b - v a) / ((1 + v a) * (1 + v b)))| :=
        abs_add_le _ _
    _ ≤ Lu * |a - b| + Bu * (Lv * |a - b|) := by
        rw [abs_mul]
        exact add_le_add h1 (mul_le_mul (hub b) h2 (abs_nonneg _) hBu)
    _ = (Lu + Bu * Lv) * |a - b| := by ring

/-- Lipschitz constant of `Pk'`. -/
def CL (M : ℝ) : ℝ := 192 + 128 * π * |M| + 16 * π ^ 2 * M ^ 2

/-- Slope bound of the `k`-th wiggle. -/
def Bk (A K : ℝ) (k : ℕ) : ℝ := A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ))))

section
variable {A K θs mu : ℝ} {sc : ℕ → ℝ} (hς : ∀ k, 0 < sc k)
include hς

lemma lip_Wk' (hA : 0 ≤ A) (k : ℕ) :
    Lip (Wk' A K θs sc k) (A * (CL (Mf K (k + 1)) / sc k)) := by
  have hs := hς k
  intro a b
  unfold Wk' tp'
  have h := lip_Pk' (Mf K (k + 1)) ((θs - a) / sc k - 2 * ((k + 1 : ℕ) : ℝ))
    ((θs - b) / sc k - 2 * ((k + 1 : ℕ) : ℝ))
  have hx : (θs - a) / sc k - 2 * ((k + 1 : ℕ) : ℝ) - ((θs - b) / sc k - 2 * ((k + 1 : ℕ) : ℝ)) =
      (b - a) / sc k := by field_simp; ring
  rw [hx, abs_div, abs_of_pos hs, abs_sub_comm b a] at h
  rw [show ∀ x y : ℝ, -(A * x) - -(A * y) = -(A * (x - y)) from fun x y => by ring, abs_neg,
    abs_mul, abs_of_nonneg hA]
  calc _ ≤ A * ((192 + 128 * π * |Mf K (k + 1)| + 16 * π ^ 2 * Mf K (k + 1) ^ 2) * (|a - b| / sc k)) :=
        mul_le_mul_of_nonneg_left h hA
    _ = A * (CL (Mf K (k + 1)) / sc k) * |a - b| := by unfold CL; field_simp

lemma lip_Wk'_mirror (hA : 0 ≤ A) (k : ℕ) :
    Lip (fun θ => Wk' A K θs sc k (2 * mu - θ)) (A * (CL (Mf K (k + 1)) / sc k)) := by
  have hL : 0 ≤ A * (CL (Mf K (k + 1)) / sc k) := by
    have := hς k; unfold CL; positivity
  have := lip_comp_affine (lip_Wk' hς hA k (K := K) (θs := θs)) hL (-1) (2 * mu)
  intro a b
  have h := this a b
  simp only [abs_neg, abs_one, mul_one] at h
  have e : ∀ θ, 2 * mu - θ = -1 * θ + 2 * mu := fun θ => by ring
  show |Wk' A K θs sc k (2 * mu - a) - Wk' A K θs sc k (2 * mu - b)| ≤ _
  rw [e a, e b]; exact h

lemma lip_lowW' (hA : 0 ≤ A) (n : ℕ) :
    Lip (lowW' A K θs mu sc n) (∑ k ∈ Finset.range n, 2 * (A * (CL (Mf K (k + 1)) / sc k))) := by
  have : ∀ k, Lip (fun θ => Wk' A K θs sc k θ - Wk' A K θs sc k (2 * mu - θ))
      (2 * (A * (CL (Mf K (k + 1)) / sc k))) := by
    intro k
    have h := lip_add (lip_Wk' hς hA k (K := K) (θs := θs))
      (lip_const_mul (lip_Wk'_mirror hς hA k (K := K) (θs := θs) (mu := mu)) (-1))
    intro a b
    have := h a b
    simp only [abs_neg, abs_one, one_mul] at this
    calc _ = |Wk' A K θs sc k a + -1 * Wk' A K θs sc k (2 * mu - a) -
          (Wk' A K θs sc k b + -1 * Wk' A K θs sc k (2 * mu - b))| := by ring_nf
      _ ≤ _ := this
      _ = _ := by ring
  exact lip_sum this n

lemma lowW'_bound (hA : 0 ≤ A) (hK : 0 ≤ K) (n : ℕ) (θ : ℝ) :
    |lowW' A K θs mu sc n θ| ≤ ∑ k ∈ Finset.range n, 2 * Bk A K k := by
  unfold lowW'
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have h1 := Wk'_bound hς hA hK k θ (θs := θs)
  have h2 := Wk'_bound hς hA hK k (2 * mu - θ) (θs := θs)
  unfold Bk
  calc _ ≤ |Wk' A K θs sc k θ| + |Wk' A K θs sc k (2 * mu - θ)| := abs_sub _ _
    _ ≤ _ := by linarith

lemma lowW_nonneg (hA : 0 ≤ A) (n : ℕ) (θ : ℝ) : 0 ≤ lowW A K θs mu sc n θ :=
  Finset.sum_nonneg fun k _ => add_nonneg (Wk_nonneg hς hA k θ) (Wk_nonneg hς hA k _)

lemma lip_lowW (hA : 0 ≤ A) (hK : 0 ≤ K) (n : ℕ) :
    Lip (lowW A K θs mu sc n) (∑ k ∈ Finset.range n, 2 * Bk A K k) := by
  have : ∀ k, Lip (fun θ => Wk A K θs sc k θ + Wk A K θs sc k (2 * mu - θ)) (2 * Bk A K k) := by
    intro k
    have h1 : Lip (Wk A K θs sc k) (Bk A K k) :=
      lip_of_hasDerivAt (Wk_hasDerivAt hς k) (fun x => Wk'_bound hς hA hK k x)
    have hB : 0 ≤ Bk A K k := by unfold Bk; positivity
    have h2 := lip_comp_affine h1 hB (-1) (2 * mu)
    have h3 := lip_add h1 h2
    intro a b
    have := h3 a b
    simp only [abs_neg, abs_one, mul_one] at this
    have e : ∀ θ, 2 * mu - θ = -1 * θ + 2 * mu := fun θ => by ring
    show |Wk A K θs sc k a + Wk A K θs sc k (2 * mu - a) -
      (Wk A K θs sc k b + Wk A K θs sc k (2 * mu - b))| ≤ _
    rw [e a, e b]
    calc _ ≤ (Bk A K k + Bk A K k) * |a - b| := this
      _ = 2 * Bk A K k * |a - b| := by ring
  exact lip_sum this n

end

/-- The low part of the log-derivative. -/
def s1 (hl : ℝ → ℝ) (A K θs mu : ℝ) (sc : ℕ → ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  hl θ + lowW' A K θs mu sc n θ / (1 + lowW A K θs mu sc n θ)

set_option maxHeartbeats 1000000 in
/-- **Single crossing for the comb prior at a noise level between comb scales.** -/
theorem comb_crossing {a K A θs mu cmax : ℝ} (hcmax : 0 < cmax) (kappa : ℝ → ℝ) {sc : ℕ → ℝ}
    {h h' hl : ℝ → ℝ} {Hb Lh Sh : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hς : ∀ k, 0 < sc k) (hsep : ∀ k, sc (k + 1) * (2 * k + 5) ≤ sc k) (hθ : θs ≤ mu)
    (hhd : ∀ t, HasDerivAt h (h' t) t) (hhpos : ∀ t, 0 < h t) (hhb : ∀ t, h t ≤ Hb)
    (hhi : Integrable h) (hl_eq : ∀ t, h' t = h t * hl t) (hlL : Lip hl Lh) (hlb : ∀ t, |hl t| ≤ Sh)
    {ς : ℝ} (hς0 : 0 < ς)
    (hA3 : (⟨cmax, hcmax, kappa, mu, pr h A K θs mu sc, qtail a K⟩ : RegimeGame).Assumption3 ς)
    (n : ℕ) (hsumn : Summable (fun k : ℕ =>
      A * (16 + 4 * π * (K * exp (2 * ((k + n + 1 : ℕ) : ℝ)))) * sc (k + n)))
    {E0 c : ℝ} (hE0 : 0 ≤ E0) (hc : 0 < c)
    (hSς : (Sh + ∑ k ∈ Finset.range n, 2 * Bk A K k) * ς ≤ 1 / 4)
    (hcond : (1 + 2 * a + ς) * (1 + 2 * a) *
        exp (2 * ∑' k : ℕ, A * (16 + 4 * π * (K * exp (2 * ((k + n + 1 : ℕ) : ℝ)))) * sc (k + n) +
          2 * E0) *
        (15 * (Lh + ∑ k ∈ Finset.range n, 2 * (A * (CL (Mf K (k + 1)) / sc k)) +
            (∑ k ∈ Finset.range n, 2 * Bk A K k) * (∑ k ∈ Finset.range n, 2 * Bk A K k)) * ς +
          2 * (∑' k : ℕ, A * (16 + 4 * π * (K * exp (2 * ((k + n + 1 : ℕ) : ℝ)))) * sc (k + n)) / ς) <
        1 / (4 * (1 + 2 * a)))
    (hlev1 : 2 / 3 * ((1 + 2 * a) / (1 / (4 * (1 + 2 * a)))) ^ 2 *
        exp (3 * (2 * ∑' k : ℕ, A * (16 + 4 * π * (K * exp (2 * ((k + n + 1 : ℕ) : ℝ)))) * sc (k + n)) +
          5 / 4) * exp (-(3 / 4 * E0)) < c / (1 + c))
    (hlev2 : c / (1 + c) < 1 - 2 / 3 * ((1 + 2 * a) / (1 / (4 * (1 + 2 * a)))) ^ 2 *
        exp (3 * (2 * ∑' k : ℕ, A * (16 + 4 * π * (K * exp (2 * ((k + n + 1 : ℕ) : ℝ)))) * sc (k + n)) +
          5 / 4) * exp (-(3 / 4 * E0))) :
    ∃ xs : ℝ,
      (∀ y < xs, 0 < (⟨cmax, hcmax, kappa, mu, pr h A K θs mu sc, qtail a K⟩ : RegimeGame).gain ς c
        (RegimeGame.cutoff y).1 y) ∧
      (∀ y, xs < y → (⟨cmax, hcmax, kappa, mu, pr h A K θs mu sc, qtail a K⟩ : RegimeGame).gain ς c
        (RegimeGame.cutoff y).1 y < 0) := by
  set Ω := 2 * ∑' k : ℕ, A * (16 + 4 * π * (K * exp (2 * ((k + n + 1 : ℕ) : ℝ)))) * sc (k + n)
    with hΩdef
  have hZ := Zp_pos hς hsep hA hhd hhpos hhb hhi (K := K) (θs := θs) (mu := mu)
  -- the derivative identity
  have hp' : ∀ t, pr' h h' A K θs mu sc t =
      pr h A K θs mu sc t * (s1 hl A K θs mu sc n t + s2 A K θs mu sc n t) := by
    intro t
    have h1 := Wt_nonneg hς hsep hA (K := K) (θs := θs) (mu := mu) t
    have h2 := lowW_nonneg hς hA n t (K := K) (θs := θs) (mu := mu)
    have h3 := hhpos t
    unfold pr pr' s1 s2
    rw [hl_eq t]
    field_simp
    ring
  -- bound on the prior
  have hpP : ∀ t, pr h A K θs mu sc t ≤ Hb * (1 + 2 * (A * sc 0)) / Zp h A K θs mu sc := by
    intro t
    unfold pr
    apply div_le_div_of_nonneg_right _ hZ.le
    have h1 := Wt_nonneg hς hsep hA (K := K) (θs := θs) (mu := mu) t
    have h2 := Wt_le hς hsep hA (K := K) (θs := θs) (mu := mu) t
    exact mul_le_mul (hhb t) (by linarith) (by linarith) (le_trans (hhpos t).le (hhb t))
  -- the low part
  have hBn : 0 ≤ ∑ k ∈ Finset.range n, 2 * Bk A K k :=
    Finset.sum_nonneg fun k _ => by unfold Bk; positivity
  have hs1 : Lip (s1 hl A K θs mu sc n) (Lh + (∑ k ∈ Finset.range n, 2 * (A * (CL (Mf K (k + 1)) / sc k)) +
      (∑ k ∈ Finset.range n, 2 * Bk A K k) * (∑ k ∈ Finset.range n, 2 * Bk A K k))) := by
    have hq := lip_div_one_add (lip_lowW' hς hA n (K := K) (θs := θs) (mu := mu))
      (lip_lowW hς hA hK n (θs := θs) (mu := mu)) (lowW'_bound hς hA hK n) (lowW_nonneg hς hA n) hBn
    exact lip_add hlL hq
  have hs1b : ∀ t, |s1 hl A K θs mu sc n t| ≤ Sh + ∑ k ∈ Finset.range n, 2 * Bk A K k := by
    intro t
    unfold s1
    calc _ ≤ |hl t| + |lowW' A K θs mu sc n t / (1 + lowW A K θs mu sc n t)| := abs_add_le _ _
      _ ≤ Sh + ∑ k ∈ Finset.range n, 2 * Bk A K k := add_le_add (hlb t)
          ((abs_div_one_add_le _ _ (lowW_nonneg hς hA n t)).trans (lowW'_bound hς hA hK n t))
  -- the high part
  obtain ⟨hgi, hgint⟩ := gWn_int hς hsep hA hK n hsumn (θs := θs)
  have hdom_i : Integrable (fun t => gWn A K θs sc n t + gWn A K θs sc n (2 * mu - t)) :=
    hgi.add (hgi.comp_sub_left (2 * mu))
  have hWt'eq : Wt' A K θs mu sc = deriv (Wt A K θs mu sc) := by
    funext t; exact (Wt_hasDerivAt hς hsep hA t).deriv.symm
  have hcont_low : Continuous (lowW A K θs mu sc n) := by
    unfold lowW
    exact continuous_finset_sum _ fun k _ =>
      ((Wk_cont hς k).add ((Wk_cont hς k).comp (continuous_const.sub continuous_id)))
  have hcont_low' : Continuous (lowW' A K θs mu sc n) := by
    unfold lowW'
    exact continuous_finset_sum _ fun k _ =>
      ((Wk'_cont k).sub ((Wk'_cont k).comp (continuous_const.sub continuous_id)))
  have hmeas : Measurable (s2 A K θs mu sc n) := by
    unfold s2
    rw [hWt'eq]
    refine ((measurable_deriv _).div (measurable_const.add (Wt_cont hς hsep hA).measurable)).sub ?_
    exact hcont_low'.measurable.div (measurable_const.add hcont_low.measurable)
  have hs2i : Integrable (s2 A K θs mu sc n) :=
    hdom_i.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]; exact s2_bound hς hsep hA hθ n t)
  have hΩ : ∫ t, |s2 A K θs mu sc n t| ≤ Ω := by
    calc ∫ t, |s2 A K θs mu sc n t| ≤ ∫ t, (gWn A K θs sc n t + gWn A K θs sc n (2 * mu - t)) :=
          integral_mono hs2i.abs hdom_i fun t => s2_bound hς hsep hA hθ n t
      _ = 2 * ∫ t, gWn A K θs sc n t := by
          rw [integral_add hgi (hgi.comp_sub_left (2 * mu)),
            integral_sub_left_eq_self (gWn A K θs sc n) volume (2 * mu)]
          ring
      _ ≤ Ω := by rw [hΩdef]; linarith
  have hc1 : (0 : ℝ) < 1 / (4 * (1 + 2 * a)) := by positivity
  exact ReputationExit.single_crossing_quantitative _ (pr' h h' A K θs mu sc) (s1 hl A K θs mu sc n)
    (s2 A K θs mu sc n) (qtail' a K) ((1 + 2 * a + 2 * a * (32 + 8 * π * K)) / 2)
    (1 / (4 * (1 + 2 * a))) (1 + 2 * a) (Sh + ∑ k ∈ Finset.range n, 2 * Bk A K k)
    (Hb * (1 + 2 * (A * sc 0)) / Zp h A K θs mu sc)
    (Lh + (∑ k ∈ Finset.range n, 2 * (A * (CL (Mf K (k + 1)) / sc k)) +
      (∑ k ∈ Finset.range n, 2 * Bk A K k) * (∑ k ∈ Finset.range n, 2 * Bk A K k))) Ω ς E0 c
    hς0 hA3 (pr_hasDerivAt hς hsep hA hhd hhpos hhb hhi) hpP hp' hs1 hs1b hs2i hΩ
    qtail_hasDerivAt (qtail'_bound ha hK) hc1 (qtail_lo ha) (qtail_hi ha) hSς hE0
    (by convert hcond using 3; ring) hc hlev1 hlev2

end

end ReputationExit.QA


/-! # FA5: the two-scale sech mixture `h = l f_{sA} + (1-l) f_{sB}` -/

namespace ReputationExit.FA

open MeasureTheory Set Filter Topology Real ReputationExit.CF ReputationExit.QS ReputationExit.FX
open ReputationExit.QA

noncomputable section

/-- The mixture. -/
def hm (l sA sB x : ℝ) : ℝ := l * fs sA x + (1 - l) * fs sB x

/-- Its derivative. -/
def hm' (l sA sB x : ℝ) : ℝ := l * fs' sA x + (1 - l) * fs' sB x

/-- Its second derivative. -/
def hm'' (l sA sB x : ℝ) : ℝ := l * fs'' sA x + (1 - l) * fs'' sB x

/-- Its score. -/
def hsc (l sA sB x : ℝ) : ℝ := hm' l sA sB x / hm l sA sB x

variable {l sA sB : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hsB : 0 < sB) (hsAB : sB ≤ sA)
include hl0 hl1

lemma hm_pos (x : ℝ) : 0 < hm l sA sB x := by
  unfold hm
  have := fs_pos (s := sA) x; have := fs_pos (s := sB) x
  have : 0 < 1 - l := by linarith
  positivity

lemma hm_le_one (x : ℝ) : hm l sA sB x ≤ 1 := by
  unfold hm
  have := fs_le_one (s := sA) x; have := fs_le_one (s := sB) x
  nlinarith

omit hl0 hl1 in
lemma hm_cont : Continuous (hm l sA sB) := by
  unfold hm; exact (continuous_const.mul fs_cont).add (continuous_const.mul fs_cont)

omit hl0 hl1 in
lemma hm_symm (x : ℝ) : hm l sA sB (3 / 4 + x) = hm l sA sB (3 / 4 - x) := by
  unfold hm; rw [fs_symm, fs_symm]

include hsB hsAB

omit hl0 hl1 in
lemma hm_hasDerivAt (x : ℝ) : HasDerivAt (hm l sA sB) (hm' l sA sB x) x := by
  have hsA : 0 < sA := lt_of_lt_of_le hsB hsAB
  unfold hm hm'
  exact ((fs_hasDerivAt hsA x).const_mul l).add ((fs_hasDerivAt hsB x).const_mul (1 - l))

omit hl0 hl1 in
lemma hm'_hasDerivAt (x : ℝ) : HasDerivAt (hm' l sA sB) (hm'' l sA sB x) x := by
  have hsA : 0 < sA := lt_of_lt_of_le hsB hsAB
  unfold hm' hm''
  exact ((fs'_hasDerivAt hsA x).const_mul l).add ((fs'_hasDerivAt hsB x).const_mul (1 - l))

omit hl0 hl1 in
lemma hm_int : Integrable (hm l sA sB) := by
  have hsA : 0 < sA := lt_of_lt_of_le hsB hsAB
  unfold hm
  exact ((fs_int hsA).const_mul l).add ((fs_int hsB).const_mul (1 - l))

lemma hm'_bound (x : ℝ) : |hm' l sA sB x| ≤ hm l sA sB x / sB := by
  have hsA : 0 < sA := lt_of_lt_of_le hsB hsAB
  unfold hm' hm
  have h1 := fs'_bound hsA x
  have h2 := fs'_bound hsB x
  have h3 : fs sA x / sA ≤ fs sA x / sB := div_le_div_of_nonneg_left (fs_pos x).le hsB hsAB
  have hl' : 0 < 1 - l := by linarith
  calc |l * fs' sA x + (1 - l) * fs' sB x| ≤ |l * fs' sA x| + |(1 - l) * fs' sB x| := abs_add_le _ _
    _ = l * |fs' sA x| + (1 - l) * |fs' sB x| := by
        rw [abs_mul, abs_mul, abs_of_pos hl0, abs_of_pos hl']
    _ ≤ l * (fs sA x / sB) + (1 - l) * (fs sB x / sB) := by
        have := mul_le_mul_of_nonneg_left (h1.trans h3) hl0.le
        have := mul_le_mul_of_nonneg_left h2 hl'.le
        linarith
    _ = (l * fs sA x + (1 - l) * fs sB x) / sB := by ring

lemma hm''_bound (x : ℝ) : |hm'' l sA sB x| ≤ hm l sA sB x / sB ^ 2 := by
  have hsA : 0 < sA := lt_of_lt_of_le hsB hsAB
  unfold hm'' hm
  have h1 := fs''_bound hsA x
  have h2 := fs''_bound hsB x
  have h3 : fs sA x / sA ^ 2 ≤ fs sA x / sB ^ 2 :=
    div_le_div_of_nonneg_left (fs_pos x).le (by positivity) (pow_le_pow_left₀ hsB.le hsAB 2)
  have hl' : 0 < 1 - l := by linarith
  calc |l * fs'' sA x + (1 - l) * fs'' sB x| ≤ |l * fs'' sA x| + |(1 - l) * fs'' sB x| :=
        abs_add_le _ _
    _ = l * |fs'' sA x| + (1 - l) * |fs'' sB x| := by
        rw [abs_mul, abs_mul, abs_of_pos hl0, abs_of_pos hl']
    _ ≤ l * (fs sA x / sB ^ 2) + (1 - l) * (fs sB x / sB ^ 2) := by
        have := mul_le_mul_of_nonneg_left (h1.trans h3) hl0.le
        have := mul_le_mul_of_nonneg_left h2 hl'.le
        linarith
    _ = (l * fs sA x + (1 - l) * fs sB x) / sB ^ 2 := by ring

omit hsB hsAB in
lemma hsc_eq (x : ℝ) : hm' l sA sB x = hm l sA sB x * hsc l sA sB x := by
  unfold hsc; have := hm_pos hl0 hl1 x (sA := sA) (sB := sB); field_simp

lemma hsc_bound (x : ℝ) : |hsc l sA sB x| ≤ 1 / sB := by
  unfold hsc
  have hp := hm_pos hl0 hl1 x (sA := sA) (sB := sB)
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have := hm'_bound hl0 hl1 hsB hsAB x
  calc |hm' l sA sB x| ≤ hm l sA sB x / sB := this
    _ = 1 / sB * hm l sA sB x := by ring

lemma hsc_lip : Lip (hsc l sA sB) (2 / sB ^ 2) := by
  apply lip_of_hasDerivAt (f' := fun x => (hm'' l sA sB x * hm l sA sB x -
    hm' l sA sB x * hm' l sA sB x) / hm l sA sB x ^ 2)
  · intro x
    have hp := hm_pos hl0 hl1 x (sA := sA) (sB := sB)
    exact (hm'_hasDerivAt hsB hsAB x).div (hm_hasDerivAt hsB hsAB x) hp.ne'
  · intro x
    have hp := hm_pos hl0 hl1 x (sA := sA) (sB := sB)
    have h1 := hm'_bound hl0 hl1 hsB hsAB x
    have h2 := hm''_bound hl0 hl1 hsB hsAB x
    have e : (hm'' l sA sB x * hm l sA sB x - hm' l sA sB x * hm' l sA sB x) / hm l sA sB x ^ 2 =
        hm'' l sA sB x / hm l sA sB x - (hm' l sA sB x / hm l sA sB x) ^ 2 := by
      field_simp
    rw [e]
    have a1 : |hm'' l sA sB x / hm l sA sB x| ≤ 1 / sB ^ 2 := by
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      calc |hm'' l sA sB x| ≤ hm l sA sB x / sB ^ 2 := h2
        _ = 1 / sB ^ 2 * hm l sA sB x := by ring
    have a2 : |hm' l sA sB x / hm l sA sB x| ≤ 1 / sB := by
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      calc |hm' l sA sB x| ≤ hm l sA sB x / sB := h1
        _ = 1 / sB * hm l sA sB x := by ring
    have a3 : (hm' l sA sB x / hm l sA sB x) ^ 2 ≤ 1 / sB ^ 2 := by
      rw [← sq_abs]
      calc |hm' l sA sB x / hm l sA sB x| ^ 2 ≤ (1 / sB) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) a2 2
        _ = 1 / sB ^ 2 := by ring
    calc |hm'' l sA sB x / hm l sA sB x - (hm' l sA sB x / hm l sA sB x) ^ 2|
        ≤ |hm'' l sA sB x / hm l sA sB x| + |(hm' l sA sB x / hm l sA sB x) ^ 2| := abs_sub _ _
      _ ≤ 1 / sB ^ 2 + 1 / sB ^ 2 := by
          have : |(hm' l sA sB x / hm l sA sB x) ^ 2| = (hm' l sA sB x / hm l sA sB x) ^ 2 :=
            abs_of_nonneg (sq_nonneg _)
          rw [this]; linarith
      _ = 2 / sB ^ 2 := by ring

lemma hm'_le_hm (x : ℝ) : |hm' l sA sB x| ≤ 1 / sB * hm l sA sB x := by
  have := hm'_bound hl0 hl1 hsB hsAB x
  calc |hm' l sA sB x| ≤ hm l sA sB x / sB := this
    _ = 1 / sB * hm l sA sB x := by ring

/-! ## Local bounds near `1/2` -/

omit hl0 hl1 hsB hsAB in
lemma fs_far_le {s : ℝ} (hs : 0 < s) {d x : ℝ} (hd : d ≤ |x - 3 / 4|) :
    fs s x ≤ 2 * exp (-(d / s)) := by
  refine (fs_le hs x).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.2
  rw [neg_le_neg_iff, div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

omit hl0 hl1 hsB hsAB in
lemma fs_near_ge {s : ℝ} (hs : 0 < s) {d x : ℝ} (hd : |x - 3 / 4| ≤ d) :
    exp (-(d / s)) ≤ fs s x := by
  refine le_trans ?_ (fs_ge hs x)
  apply exp_le_exp.2
  have : 1 / s * |x - 3 / 4| ≤ d / s := by
    rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hd hs.le
  linarith

lemma hm_lo_loc (x : ℝ) (hx : x ∈ Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8)) :
    l * exp (-(3 / 8 / sA)) ≤ hm l sA sB x := by
  have hsA : 0 < sA := lt_of_lt_of_le hsB hsAB
  have hd : |x - 3 / 4| ≤ 3 / 8 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have h1 := fs_near_ge hsA hd
  unfold hm
  have := fs_pos (s := sB) x
  have hl' : 0 < 1 - l := by linarith
  nlinarith

lemma hm_hi_loc (x : ℝ) (hx : x ∈ Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8)) :
    hm l sA sB x ≤ l + 2 * exp (-(1 / 8 / sB)) := by
  have hd : 1 / 8 ≤ |x - 3 / 4| := by
    rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]
  have h1 := fs_far_le hsB hd
  unfold hm
  have := fs_le_one (s := sA) x
  have := fs_pos (s := sB) x
  have hl' : 0 < 1 - l := by linarith
  have : (1 - l) * fs sB x ≤ 2 * exp (-(1 / 8 / sB)) := by
    have : (1 - l) * fs sB x ≤ fs sB x := by nlinarith
    linarith
  nlinarith

lemma hm'_loc (x : ℝ) (hx : x ∈ Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8)) :
    |hm' l sA sB x| ≤ l / sA + 2 * exp (-(1 / 8 / sB)) / sB := by
  have hsA : 0 < sA := lt_of_lt_of_le hsB hsAB
  have hd : 1 / 8 ≤ |x - 3 / 4| := by
    rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]
  have h1 := fs_far_le hsB hd
  have hA := fs'_le hsA x
  have hB := fs'_bound hsB x
  have hl' : 0 < 1 - l := by linarith
  unfold hm'
  calc |l * fs' sA x + (1 - l) * fs' sB x| ≤ |l * fs' sA x| + |(1 - l) * fs' sB x| := abs_add_le _ _
    _ = l * |fs' sA x| + (1 - l) * |fs' sB x| := by
        rw [abs_mul, abs_mul, abs_of_pos hl0, abs_of_pos hl']
    _ ≤ l * (1 / sA) + 1 * (fs sB x / sB) := by
        have := mul_le_mul_of_nonneg_left hA hl0.le
        have : (1 - l) * |fs' sB x| ≤ 1 * (fs sB x / sB) :=
          mul_le_mul (by linarith) hB (abs_nonneg _) zero_le_one
        linarith
    _ ≤ l / sA + 2 * exp (-(1 / 8 / sB)) / sB := by
        have : fs sB x / sB ≤ 2 * exp (-(1 / 8 / sB)) / sB := div_le_div_of_nonneg_right h1 hsB.le
        rw [one_mul, mul_one_div]; linarith

lemma hm_lip_loc (t t' : ℝ) (ht : t ∈ Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8))
    (ht' : t' ∈ Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8)) :
    |hm l sA sB t - hm l sA sB t'| ≤ (l / sA + 2 * exp (-(1 / 8 / sB)) / sB) * |t - t'| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := hm l sA sB)
    (s := Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8))
    (fun x _ => (hm_hasDerivAt hsB hsAB x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hm'_loc hl0 hl1 hsB hsAB x hx)
    (convex_Icc _ _) ht' ht
  simpa [Real.norm_eq_abs] using this

/-! ## Bounds for the limit-value analysis -/

lemma hm_lo_mid (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) 1) :
    l * exp (-(1 / 4 / sA)) ≤ hm l sA sB x := by
  have hsA : 0 < sA := lt_of_lt_of_le hsB hsAB
  have hd : |x - 3 / 4| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have h1 := fs_near_ge hsA hd
  unfold hm
  have := fs_pos (s := sB) x
  have hl' : 0 < 1 - l := by linarith
  nlinarith

lemma hm_hi_low (x : ℝ) (hx : x ≤ 1 / 2) : hm l sA sB x ≤ l + 2 * exp (-(1 / 4 / sB)) := by
  have hd : 1 / 4 ≤ |x - 3 / 4| := by rw [abs_of_neg (by linarith)]; linarith
  have h1 := fs_far_le hsB hd
  unfold hm
  have := fs_le_one (s := sA) x
  have := fs_pos (s := sB) x
  have hl' : 0 < 1 - l := by linarith
  have : (1 - l) * fs sB x ≤ 2 * exp (-(1 / 4 / sB)) := by
    have : (1 - l) * fs sB x ≤ fs sB x := by nlinarith
    linarith
  nlinarith

end

end ReputationExit.FA


/-! # FA6: weighted integrals of the mixture, the variance identity, and the limit-value bounds -/

namespace ReputationExit.FA

open MeasureTheory Set Filter Topology Real ReputationExit.CF ReputationExit.QS ReputationExit.FX
open ReputationExit.QA

noncomputable section

/-- Weighted mass of a bump. -/
def Zs (w : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x, fs s x * w x

/-- Weighted second moment of a bump. -/
def Vs (w : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x, (x - 3 / 4) ^ 2 * (fs s x * w x)

/-- The mixture weight giving variance `τ`. -/
def lam (τ ZA ZB VA VB : ℝ) : ℝ := (τ * ZB - VB) / ((VA - τ * ZA) + (τ * ZB - VB))

lemma lam_props {τ ZA ZB VA VB : ℝ} (hN : 0 < τ * ZB - VB) (hD : 0 < VA - τ * ZA) :
    0 < lam τ ZA ZB VA VB ∧ lam τ ZA ZB VA VB < 1 ∧
      lam τ ZA ZB VA VB * VA + (1 - lam τ ZA ZB VA VB) * VB =
        τ * (lam τ ZA ZB VA VB * ZA + (1 - lam τ ZA ZB VA VB) * ZB) := by
  unfold lam
  refine ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith, ?_⟩
  field_simp
  ring

section
variable {w : ℝ → ℝ} (hwc : Continuous w) (hw1 : ∀ x, 1 ≤ w x) (hw2 : ∀ x, w x ≤ 2)
include hwc hw1 hw2

lemma fsw_int {s : ℝ} (hs : 0 < s) : Integrable (fun x => fs s x * w x) := by
  refine ((fs_int hs).mul_const 2).mono' (fs_cont.mul hwc).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (fs_pos x).le (by linarith [hw1 x]))]
  exact mul_le_mul_of_nonneg_left (hw2 x) (fs_pos x).le

lemma fsw_ge (s x : ℝ) : fs s x ≤ fs s x * w x := by
  have := fs_pos (s := s) x; nlinarith [hw1 x]

lemma fsw_le (s x : ℝ) : fs s x * w x ≤ 2 * fs s x := by
  have := fs_pos (s := s) x; nlinarith [hw2 x]

lemma Zs_ge {s : ℝ} (hs : 0 < s) : 2 * s ≤ Zs w s :=
  (fs_int_ge hs).trans (integral_mono (fs_int hs) (fsw_int hwc hw1 hw2 hs) (fsw_ge hwc hw1 hw2 s))

lemma Zs_le {s : ℝ} (hs : 0 < s) : Zs w s ≤ 8 * s := by
  have h := integral_mono (fsw_int hwc hw1 hw2 hs) ((fs_int hs).const_mul 2) (fsw_le hwc hw1 hw2 s)
  rw [integral_const_mul] at h
  unfold Zs; linarith [fs_int_le hs]

lemma fsqw_int {s : ℝ} (hs : 0 < s) : Integrable (fun x => (x - 3 / 4) ^ 2 * (fs s x * w x)) := by
  refine ((fsq_int hs).mul_const 2).mono'
    (((continuous_id.sub continuous_const).pow 2).mul (fs_cont.mul hwc)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h0 : 0 ≤ (x - 3 / 4) ^ 2 * (fs s x * w x) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (fs_pos x).le (by linarith [hw1 x]))
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  have := mul_le_mul_of_nonneg_left (fsw_le hwc hw1 hw2 s x) (sq_nonneg (x - 3 / 4))
  linarith

lemma Vs_le {s : ℝ} (hs : 0 < s) : Vs w s ≤ 128 * s ^ 3 := by
  have h := integral_mono (fsqw_int hwc hw1 hw2 hs) ((fsq_int hs).const_mul 2) (fun x => by
    have := mul_le_mul_of_nonneg_left (fsw_le hwc hw1 hw2 s x) (sq_nonneg (x - 3 / 4))
    show (x - 3 / 4) ^ 2 * (fs s x * w x) ≤ 2 * ((x - 3 / 4) ^ 2 * fs s x)
    linarith)
  rw [integral_const_mul] at h
  unfold Vs; linarith [fsq_int_le hs]

lemma Vs_ge {s : ℝ} (hs : 0 < s) : s ^ 3 * exp (-2) ≤ Vs w s := by
  refine (fsq_int_ge hs).trans (integral_mono (fsq_int hs) (fsqw_int hwc hw1 hw2 hs) (fun x => ?_))
  exact mul_le_mul_of_nonneg_left (fsw_ge hwc hw1 hw2 s x) (sq_nonneg _)

variable {l sA sB : ℝ} (hsB : 0 < sB) (hsAB : sB ≤ sA)
include hsB hsAB

lemma hmw_int : Integrable (fun x => hm l sA sB x * w x) := by
  have hsA : 0 < sA := lt_of_lt_of_le hsB hsAB
  have := ((fsw_int hwc hw1 hw2 hsA).const_mul l).add ((fsw_int hwc hw1 hw2 hsB).const_mul (1 - l))
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [hm, Pi.add_apply]; ring

lemma hmw_integral : ∫ x, hm l sA sB x * w x = l * Zs w sA + (1 - l) * Zs w sB := by
  have hsA : 0 < sA := lt_of_lt_of_le hsB hsAB
  have e : (fun x => hm l sA sB x * w x) = fun x => l * (fs sA x * w x) + (1 - l) * (fs sB x * w x) := by
    funext x; simp only [hm]; ring
  rw [e, integral_add ((fsw_int hwc hw1 hw2 hsA).const_mul l) ((fsw_int hwc hw1 hw2 hsB).const_mul _),
    integral_const_mul, integral_const_mul]
  rfl

lemma hmqw_int : Integrable (fun x => (x - 3 / 4) ^ 2 * (hm l sA sB x * w x)) := by
  have hsA : 0 < sA := lt_of_lt_of_le hsB hsAB
  have := ((fsqw_int hwc hw1 hw2 hsA).const_mul l).add ((fsqw_int hwc hw1 hw2 hsB).const_mul (1 - l))
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [hm, Pi.add_apply]; ring

lemma hmqw_integral : ∫ x, (x - 3 / 4) ^ 2 * (hm l sA sB x * w x) = l * Vs w sA + (1 - l) * Vs w sB := by
  have hsA : 0 < sA := lt_of_lt_of_le hsB hsAB
  have e : (fun x => (x - 3 / 4) ^ 2 * (hm l sA sB x * w x)) =
      fun x => l * ((x - 3 / 4) ^ 2 * (fs sA x * w x)) + (1 - l) * ((x - 3 / 4) ^ 2 * (fs sB x * w x)) := by
    funext x; simp only [hm]; ring
  rw [e, integral_add ((fsqw_int hwc hw1 hw2 hsA).const_mul l) ((fsqw_int hwc hw1 hw2 hsB).const_mul _),
    integral_const_mul, integral_const_mul]
  rfl

/-- The variance identity. -/
lemma variance_eq {τ : ℝ} (hN : 0 < τ * Zs w sB - Vs w sB) (hD : 0 < Vs w sA - τ * Zs w sA)
    (hl : l = lam τ (Zs w sA) (Zs w sB) (Vs w sA) (Vs w sB)) :
    ∫ x, (x - 3 / 4) ^ 2 * (hm l sA sB x * w x / ∫ t, hm l sA sB t * w t) = τ := by
  obtain ⟨h0, h1, hv⟩ := lam_props hN hD
  rw [← hl] at h0 h1 hv
  have hsA : 0 < sA := lt_of_lt_of_le hsB hsAB
  have hZ : 0 < ∫ t, hm l sA sB t * w t := by
    rw [hmw_integral hwc hw1 hw2 hsB hsAB]
    have := Zs_ge hwc hw1 hw2 hsA; have := Zs_ge hwc hw1 hw2 hsB
    have : 0 < 1 - l := by linarith
    nlinarith
  have e : (fun x => (x - 3 / 4) ^ 2 * (hm l sA sB x * w x / ∫ t, hm l sA sB t * w t)) =
      fun x => (x - 3 / 4) ^ 2 * (hm l sA sB x * w x) / ∫ t, hm l sA sB t * w t := by
    funext x; ring
  rw [e, integral_div, hmqw_integral hwc hw1 hw2 hsB hsAB, hv, hmw_integral hwc hw1 hw2 hsB hsAB]
  rw [hmw_integral hwc hw1 hw2 hsB hsAB] at hZ
  field_simp

/-- Lower tail of the weighted mixture. -/
lemma hmw_tail_le (hl0 : 0 < l) (hl1 : l < 1) {d : ℝ} (hd : 0 ≤ d) :
    ∫ x in Iio (3 / 4 - d), hm l sA sB x * w x ≤ 2 * (l * (4 * sA) + 2 * sB * exp (-(d / sB))) := by
  have hsA : 0 < sA := lt_of_lt_of_le hsB hsAB
  have hb : ∀ x ∈ Iio (3 / 4 - d), hm l sA sB x * w x ≤ 2 * (l * fs sA x + fs sB x) := by
    intro x _
    have h1 := hm_pos hl0 hl1 x (sA := sA) (sB := sB)
    have : hm l sA sB x ≤ l * fs sA x + fs sB x := by
      unfold hm; have := fs_pos (s := sB) x; nlinarith
    nlinarith [hw2 x]
  have hi : Integrable (fun x => 2 * (l * fs sA x + fs sB x)) :=
    (((fs_int hsA).const_mul l).add (fs_int hsB)).const_mul 2
  have h := setIntegral_mono_on (hmw_int hwc hw1 hw2 hsB hsAB).integrableOn hi.integrableOn
    measurableSet_Iio hb
  rw [integral_const_mul, integral_add ((fs_int hsA).integrableOn.const_mul l) (fs_int hsB).integrableOn,
    integral_const_mul] at h
  have hA : ∫ x in Iio (3 / 4 - d), fs sA x ≤ 4 * sA := by
    refine le_trans (setIntegral_le_integral (fs_int hsA) (Eventually.of_forall fun x => (fs_pos x).le))
      (fs_int_le hsA)
  have hB := fs_tail_le hsB hd
  have := mul_le_mul_of_nonneg_left hA hl0.le
  linarith

lemma hmw_tail_ge (hl0 : 0 < l) (hl1 : l < 1) {d : ℝ} (hd : 0 ≤ d) :
    l * (sA * exp (-(d / sA))) ≤ ∫ x in Iio (3 / 4 - d), hm l sA sB x * w x := by
  have hsA : 0 < sA := lt_of_lt_of_le hsB hsAB
  have hb : ∀ x ∈ Iio (3 / 4 - d), l * fs sA x ≤ hm l sA sB x * w x := by
    intro x _
    have h1 := hm_pos hl0 hl1 x (sA := sA) (sB := sB)
    have : l * fs sA x ≤ hm l sA sB x := by
      unfold hm; have := fs_pos (s := sB) x; nlinarith
    nlinarith [hw1 x]
  have h := setIntegral_mono_on ((fs_int hsA).const_mul l).integrableOn
    (hmw_int hwc hw1 hw2 hsB hsAB).integrableOn measurableSet_Iio hb
  rw [integral_const_mul] at h
  have := mul_le_mul_of_nonneg_left (fs_tail_ge hsA hd) hl0.le
  linarith

end

end

end ReputationExit.FA


/-! # FA7: explicit numerics for the two-scale prior with `sA = 4000` and tiny `sB = s` -/

namespace ReputationExit.FA

open MeasureTheory Set Filter Topology Real

noncomputable section

/-- The a priori lower bound on the mixture weight. -/
def lamlo (s : ℝ) : ℝ := 384 * s ^ 3 / (128 * 4000 ^ 3 + 2048 * s ^ 3)

lemma exp_neg_le_poly {s : ℝ} (hs : 0 < s) : exp (-(1 / 8 / s)) ≤ 3932160 * s ^ 5 := by
  have h := pow_div_factorial_le_exp (x := 1 / 8 / s) (by positivity) 5
  have h5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [h5] at h
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have hy : (1 / 8 / s) ^ 5 / 120 * (3932160 * s ^ 5) = 1 := by field_simp; norm_num
  have : 0 ≤ 3932160 * s ^ 5 := by positivity
  nlinarith

lemma lamlo_pos {s : ℝ} (hs : 0 < s) : 0 < lamlo s := by unfold lamlo; positivity

/-- The tail of the narrow bump is negligible against the mixture weight. -/
lemma tail_small {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 10 ^ 22) :
    2 * exp (-(1 / 8 / s)) / s ≤ lamlo s / 10 ^ 4 := by
  have he := exp_neg_le_poly hs
  have h1 : 2 * exp (-(1 / 8 / s)) / s ≤ 7864320 * s ^ 4 := by
    rw [div_le_iff₀ hs]; nlinarith
  refine h1.trans ?_
  unfold lamlo
  have hs3 : s ^ 3 ≤ 1 := by
    have : s ≤ 1 := hs1.trans (by norm_num)
    exact pow_le_one₀ hs.le this
  rw [div_div, le_div_iff₀ (by positivity)]
  have hpos : 0 < s ^ 3 := by positivity
  have : 7864320 * s * ((128 * 4000 ^ 3 + 2048 * s ^ 3) * 10 ^ 4) ≤ 384 := by
    have : 7864320 * s * ((128 * 4000 ^ 3 + 2048 * s ^ 3) * 10 ^ 4) ≤
        7864320 * (1 / 10 ^ 22) * ((128 * 4000 ^ 3 + 2048) * 10 ^ 4) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hs1 (by norm_num)) _ (by positivity) (by positivity)
      nlinarith
    linarith [show (7864320 : ℝ) * (1 / 10 ^ 22) * ((128 * 4000 ^ 3 + 2048) * 10 ^ 4) ≤ 384 by norm_num]
  nlinarith

lemma exp_two_lt : exp 2 < 8 := by
  have h := exp_one_lt_d9
  have : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
  rw [this]; nlinarith [exp_pos 1]

/-- The mixture weight lies between its a priori bounds. -/
lemma lam_bounds {s ZA ZB VA VB : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 10 ^ 22)
    (hZA1 : 2 * 4000 ≤ ZA) (hZA2 : ZA ≤ 8 * 4000) (hZB1 : 2 * s ≤ ZB) (hZB2 : ZB ≤ 8 * s)
    (hVA1 : 4000 ^ 3 * exp (-2) ≤ VA) (hVA2 : VA ≤ 128 * 4000 ^ 3) (hVB0 : 0 ≤ VB)
    (hVB2 : VB ≤ 128 * s ^ 3) :
    0 < 256 * s ^ 2 * ZB - VB ∧ 0 < VA - 256 * s ^ 2 * ZA ∧
      lamlo s ≤ lam (256 * s ^ 2) ZA ZB VA VB ∧ lam (256 * s ^ 2) ZA ZB VA VB ≤ s / (32 * 4000) := by
  have he : 1 / 8 < exp (-2) := by
    rw [exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos _)]; norm_num; exact exp_two_lt
  have hs2 : s ^ 2 ≤ 1 / 10 ^ 44 := by
    have : s ^ 2 ≤ (1 / 10 ^ 22) ^ 2 := pow_le_pow_left₀ hs.le hs1 2
    linarith [show ((1 : ℝ) / 10 ^ 22) ^ 2 = 1 / 10 ^ 44 by norm_num]
  have hN : 384 * s ^ 3 ≤ 256 * s ^ 2 * ZB - VB := by nlinarith
  have hD : 4000 ^ 3 / 16 ≤ VA - 256 * s ^ 2 * ZA := by nlinarith
  have hN0 : 0 < 256 * s ^ 2 * ZB - VB := lt_of_lt_of_le (by positivity) hN
  have hD0 : 0 < VA - 256 * s ^ 2 * ZA := lt_of_lt_of_le (by norm_num) hD
  refine ⟨hN0, hD0, ?_, ?_⟩
  · unfold lam lamlo
    have hM : (VA - 256 * s ^ 2 * ZA) + (256 * s ^ 2 * ZB - VB) ≤ 128 * 4000 ^ 3 + 2048 * s ^ 3 := by
      nlinarith
    calc 384 * s ^ 3 / (128 * 4000 ^ 3 + 2048 * s ^ 3)
        ≤ (256 * s ^ 2 * ZB - VB) / (128 * 4000 ^ 3 + 2048 * s ^ 3) :=
          div_le_div_of_nonneg_right hN (by positivity)
      _ ≤ (256 * s ^ 2 * ZB - VB) / ((VA - 256 * s ^ 2 * ZA) + (256 * s ^ 2 * ZB - VB)) :=
          div_le_div_of_nonneg_left hN0.le (by positivity) hM
  · unfold lam
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (256 * s ^ 2 * ZB - VB) ≤ 2048 * s ^ 3 := by nlinarith
    have h2 : (256 * s ^ 2 * ZB - VB) * (32 * 4000) ≤ 2048 * s ^ 3 * (32 * 4000) := by nlinarith
    have h3 : 2048 * s ^ 3 * (32 * 4000) ≤ s * (4000 ^ 3 / 16) := by
      have : 2048 * s ^ 2 * (32 * 4000) ≤ 4000 ^ 3 / 16 := by nlinarith
      nlinarith
    have h4 : s * (4000 ^ 3 / 16) ≤ s * ((VA - 256 * s ^ 2 * ZA) + (256 * s ^ 2 * ZB - VB)) := by
      apply mul_le_mul_of_nonneg_left _ hs.le; linarith
    linarith

/-! ## The crossing-failure numerics -/

lemma exp_small_le {x : ℝ} (hx : 0 ≤ x) : 1 - x ≤ exp (-x) := by
  have := add_one_le_exp (-x); linarith

section
variable {s l : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 10 ^ 22) (hl0 : 0 < l) (hlo : lamlo s ≤ l)
include hs hs1 hl0 hlo

lemma T_le : 2 * exp (-(1 / 8 / s)) / s ≤ l / 10 ^ 4 :=
  (tail_small hs hs1).trans (div_le_div_of_nonneg_right hlo (by norm_num))

lemma E_le : 2 * exp (-(1 / 8 / s)) ≤ l / 10 ^ 4 := by
  have h := T_le hs hs1 hl0 hlo
  have hs' : s ≤ 1 := hs1.trans (by norm_num)
  have : 2 * exp (-(1 / 8 / s)) ≤ 2 * exp (-(1 / 8 / s)) / s := by
    rw [le_div_iff₀ hs]; have := exp_pos (-(1 / 8 / s)); nlinarith
  linarith

lemma E4_le : 2 * exp (-(1 / 4 / s)) ≤ l / 10 ^ 4 := by
  have h := E_le hs hs1 hl0 hlo
  have : exp (-(1 / 4 / s)) ≤ exp (-(1 / 8 / s)) := by
    apply exp_le_exp.2; rw [neg_le_neg_iff]; apply div_le_div_of_nonneg_right _ hs.le; norm_num
  linarith

lemma cf_hK : 10 ^ 6 * ((l / 4000 + 2 * exp (-(1 / 8 / s)) / s) + (l + 2 * exp (-(1 / 8 / s)))) ≤
    10 ^ 7 * (1 / 2 * 1 * (l * exp (-(3 / 8 / 4000)))) := by
  have h1 := T_le hs hs1 hl0 hlo
  have h2 := E_le hs hs1 hl0 hlo
  have h3 := exp_small_le (x := 3 / 8 / 4000) (by norm_num)
  nlinarith

lemma cf_hη : l / 4000 + 2 * exp (-(1 / 8 / s)) / s ≤ l * exp (-(3 / 8 / 4000)) / 2000 := by
  have h1 := T_le hs hs1 hl0 hlo
  have h3 := exp_small_le (x := 3 / 8 / 4000) (by norm_num)
  nlinarith

lemma cf_hm {m : ℕ} (hm : 600 ≤ m) :
    (l + 2 * exp (-(1 / 8 / s))) * 1 * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 2)) ≤
      l * exp (-(3 / 8 / 4000)) / 1000 := by
  have h2 := E_le hs hs1 hl0 hlo
  have h3 := exp_small_le (x := 3 / 8 / 4000) (by norm_num)
  have hm' : (600 : ℝ) ≤ m := by exact_mod_cast hm
  have he : exp (-(2 * ((m + 1 : ℕ) : ℝ) + 2)) ≤ 1 / 1205 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    have := add_one_le_exp (2 * ((m + 1 : ℕ) : ℝ) + 2)
    push_cast at this ⊢
    norm_num; linarith
  have hep := exp_pos (-(2 * ((m + 1 : ℕ) : ℝ) + 2))
  nlinarith

/-! ## The limit-value numerics -/

variable {Z : ℝ} (hZ1 : l * (2 * 4000) ≤ Z) (hZ2 : s ≤ Z)
include hZ1 hZ2

lemma hm_hκ :
    16 * (1 / 10 ^ 6) * (2 * (l * (4 * 4000) + 2 * s * exp (-(1 / 4 / s))) / Z) <
      l * exp (-(1 / 4 / 4000)) / Z := by
  have hZ : 0 < Z := lt_of_lt_of_le hs hZ2
  have h2 := E4_le hs hs1 hl0 hlo
  have hs' : s ≤ 1 := hs1.trans (by norm_num)
  have h4 : 2 * s * exp (-(1 / 4 / s)) ≤ l / 10 ^ 4 := by
    have := exp_pos (-(1 / 4 / s)); nlinarith
  have h3 := exp_small_le (x := 1 / 4 / 4000) (by norm_num)
  rw [mul_div_assoc', div_lt_div_iff_of_pos_right hZ]
  nlinarith

lemma hm_hU (hl2 : l ≤ s / (32 * 4000)) :
    2 * (l * (4 * 4000) + 2 * s * exp (-(1 / 4 / s))) / Z ≤ 1 / 2 := by
  have hZ : 0 < Z := lt_of_lt_of_le hs hZ2
  have h2 := E4_le hs hs1 hl0 hlo
  have hs' : s ≤ 1 := hs1.trans (by norm_num)
  have h5 : exp (-(1 / 4 / s)) ≤ 1 / 16 := by
    have : exp (-(1 / 4 / s)) ≤ exp (-4) := by
      apply exp_le_exp.2; rw [neg_le_neg_iff, le_div_iff₀ hs]
      have : s ≤ 1 / 10 ^ 22 := hs1
      nlinarith
    have h44 : exp (-4) ≤ 1 / 16 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      have := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
      have e4 : exp 4 = exp 2 * exp 2 := by rw [← exp_add]; norm_num
      norm_num at this ⊢; rw [e4]; nlinarith
    linarith
  rw [div_le_iff₀ hZ]
  have : 0 ≤ s * exp (-(1 / 4 / s)) := by positivity
  nlinarith

lemma hm_hB :
    2 * (l + 2 * exp (-(1 / 4 / s))) / Z / 2 +
      2 * (l + 2 * exp (-(1 / 4 / s))) / Z / (4 * (l * (4000 * exp (-(103 / 404 / 4000))) / Z)) +
      (2 * (l + 2 * exp (-(1 / 4 / s))) / Z) ^ 2 * (51 / 50 - 1) /
        (8 * (l * (4000 * exp (-(103 / 404 / 4000))) / Z)) < 100 := by
  have hZ : 0 < Z := lt_of_lt_of_le hs hZ2
  have h2 := E4_le hs hs1 hl0 hlo
  have h3 := exp_small_le (x := 103 / 404 / 4000) (by norm_num)
  set M := 2 * (l + 2 * exp (-(1 / 4 / s))) / Z with hM
  set L := l * (4000 * exp (-(103 / 404 / 4000))) / Z with hL
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hM1 : M ≤ 1 / 1000 := by
    rw [hM, div_le_iff₀ hZ]; nlinarith
  have hL0 : 0 < L := by rw [hL]; positivity
  have hML : M ≤ L / 1000 := by
    have : L / 1000 = (l * (4000 * exp (-(103 / 404 / 4000))) / 1000) / Z := by rw [hL]; ring
    rw [this, hM]; apply div_le_div_of_nonneg_right _ hZ.le; nlinarith
  have e1 : M / (4 * L) ≤ 1 / 4000 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have e2 : M ^ 2 * (51 / 50 - 1) / (8 * L) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

end

end

end ReputationExit.FA



namespace ReputationExit.FN22CAux

open ReputationExit MeasureTheory Set Filter Topology

theorem gainMixed_pure' (G : RegimeGame) (ς : ℝ) {C : Set ℝ} (c : C) (π : ℝ → ℝ) (x : ℝ) :
    G.gainMixed ς (PMF.pure c) π x = G.gain ς c π x := by
  unfold RegimeGame.gainMixed
  rw [tsum_eq_single c]
  · simp
  · intro b hb
    simp [PMF.pure_apply, hb]

/-- The Nash set at a pure cost depends only on the cost, not on the ambient action set. -/
theorem nash_transfer (G : RegimeGame) (ς : ℝ) {C C' : Set ℝ} (c : C) (c' : C')
    (h : (c : ℝ) = c') : G.nash ς (PMF.pure c) = G.nash ς (PMF.pure c') := by
  ext π
  simp only [RegimeGame.nash, Set.mem_ofPred_eq, gainMixed_pure', h]

theorem tail_lt_one (p : ℝ → ℝ) (hpc : Continuous p) (hppos : ∀ x, 0 < p x)
    (hpi : Integrable p) (hp1 : ∫ x, p x = 1) (t : ℝ) : ∫ θ in Ici t, p θ < 1 := by
  have h := intervalIntegral.integral_Ici_sub_Ici' (μ := volume) (f := p) (a := t - 1) (b := t)
    hpi.integrableOn hpi.integrableOn
  have hpos : 0 < ∫ x in (t - 1)..t, p x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hpc.intervalIntegrable _ _)
      (fun x _ => hppos x) (by linarith)
  have hle : ∫ θ in Ici (t - 1), p θ ≤ ∫ θ, p θ :=
    setIntegral_le_integral hpi (Eventually.of_forall fun x => (hppos x).le)
  linarith

theorem tail_eq (p : ℝ → ℝ) (hpi : Integrable p) (hp1 : ∫ x, p x = 1) (t : ℝ) :
    1 - ∫ θ in Iic t, p θ = ∫ θ in Ici t, p θ := by
  have h := intervalIntegral.integral_Iic_add_Ioi (μ := volume) (f := p) (b := t)
    hpi.integrableOn hpi.integrableOn
  rw [integral_Ici_eq_integral_Ioi]
  linarith

theorem tail_cont (p : ℝ → ℝ) (hpc : Continuous p) (hpi : Integrable p) :
    Continuous (fun t => ∫ θ in Ici t, p θ) := by
  have e : (fun t => ∫ θ in Ici t, p θ) =
      fun t => (∫ θ in Ici (0 : ℝ), p θ) - ∫ x in (0 : ℝ)..t, p x := by
    funext t
    have h := intervalIntegral.integral_Ici_sub_Ici' (μ := volume) (f := p) (a := (0 : ℝ))
      (b := t) hpi.integrableOn hpi.integrableOn
    linarith
  rw [e]
  refine continuous_const.sub ?_
  exact continuous_iff_continuousAt.2 fun t => (hpc.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

theorem gmono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) : a / (1 - a) ≤ b / (1 - b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem main (G : RegimeGame) (hκ : G.CostStanding) (hκ' : HasDerivAt G.kappa 0 0)
    (ς1 : ℝ) (hς1 : 0 < ς1) (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς) :
    (∀ c ∈ G.cstarZero, c ≠ 0) ∧ ∃ r > 0, ∀ c ∈ G.cstarZero, r ≤ c := by
  obtain ⟨_, hκm, hκ0, _⟩ := hκ
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, hp1, -⟩ :=
    hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  set F : ℝ → ℝ := fun t => ∫ θ in Ici t, G.p θ with hF
  have hFlt : ∀ t, F t < 1 := fun t => tail_lt_one G.p hpc hppos hpi hp1 t
  have hF0 : ∀ t, 0 ≤ F t := fun t =>
    setIntegral_nonneg measurableSet_Ici (fun x _ => (hppos x).le)
  have hFc : Continuous F := tail_cont G.p hpc hpi
  obtain ⟨-, ε, hε, hW⟩ := ReputationExit.footnote_22_limit_value_increasing G.p G.kappa hpc hpi
    (hppos 1) (hFlt 1) hκ0 hκ'
  set W0 : ℝ := F 1 / (1 - F 1) with hW0
  have hW0nn : 0 ≤ W0 := div_nonneg (hF0 1) (by linarith [hFlt 1])
  set c0 : ℝ := min (ε / 2) (G.cmax / 2) with hc0
  have hc0pos : 0 < c0 := lt_min (by linarith) (by linarith [G.cmax_pos])
  have hc0ε : c0 < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hc0cmax : c0 ≤ G.cmax := le_trans (min_le_right _ _) (by linarith [G.cmax_pos])
  set θ0 : ℝ := 1 / (1 + c0) with hθ0
  set k0 : ℝ := G.kappa c0 with hk0
  set W1 : ℝ := F θ0 * (1 - k0) / (1 - F θ0) with hW1
  have hW01 : W0 < W1 := by
    have h := hW c0 ⟨hc0pos, hc0ε⟩
    have e1 : (1 : ℝ) / (1 + 0) = 1 := by norm_num
    simp only [e1, hκ0, sub_zero, mul_one] at h
    exact h
  have hk01 : k0 < 1 := by
    by_contra hcon
    push Not at hcon
    have : W1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hF0 θ0) (by linarith)) (by linarith [hFlt θ0])
    linarith
  set d : ℝ := W1 - W0 with hd
  have hdpos : 0 < d := by linarith
  -- lower parameter η1
  set φ : ℝ → ℝ := fun η => F (θ0 + η) * (1 - k0) / (1 - F (θ0 + η)) with hφ
  have hφc : ContinuousAt φ 0 := by
    have h1 : ContinuousAt (fun η : ℝ => F (θ0 + η)) 0 :=
      (hFc.comp (continuous_const.add continuous_id)).continuousAt
    exact (h1.mul continuousAt_const).div (continuousAt_const.sub h1)
      (by simp only [add_zero]; linarith [hFlt θ0])
  have hφ0 : φ 0 = W1 := by simp only [hφ, add_zero, hW1]
  have hevφ : ∀ᶠ η in 𝓝[>] (0 : ℝ), W0 + d / 2 < φ η := by
    have : ∀ᶠ η in 𝓝 (0 : ℝ), W0 + d / 2 < φ η :=
      hφc.eventually (lt_mem_nhds (by rw [hφ0]; linarith))
    exact nhdsWithin_le_nhds this
  obtain ⟨η1, hη1φ, hη1pos⟩ := (hevφ.and self_mem_nhdsWithin).exists
  have hη1pos' : (0 : ℝ) < η1 := hη1pos
  -- upper parameter r
  set ψ : ℝ → ℝ := fun r => F (1 / (1 + r) - r) / (1 - F (1 / (1 + r) - r)) with hψ
  have hψc : ContinuousAt ψ 0 := by
    have h0 : ContinuousAt (fun r : ℝ => 1 / (1 + r) - r) 0 :=
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)).sub
        continuousAt_id
    have h1 : ContinuousAt (fun r : ℝ => F (1 / (1 + r) - r)) 0 :=
      hFc.continuousAt.comp h0
    exact h1.div (continuousAt_const.sub h1) (by
      have e : (1 : ℝ) / (1 + 0) - 0 = 1 := by norm_num
      simp only [e]; linarith [hFlt 1])
  have hψ0 : ψ 0 = W0 := by
    have e : (1 : ℝ) / (1 + 0) - 0 = 1 := by norm_num
    simp only [hψ, e, hW0]
  have hκcont : ContinuousAt G.kappa 0 := hκ'.continuousAt
  have hevr : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (ψ r < W0 + d / 2 ∧ G.kappa r < 1 ∧ r < G.cmax) ∧ 0 < r := by
    have a1 : ∀ᶠ r in 𝓝 (0 : ℝ), ψ r < W0 + d / 2 :=
      hψc.eventually (gt_mem_nhds (by rw [hψ0]; linarith))
    have a2 : ∀ᶠ r in 𝓝 (0 : ℝ), G.kappa r < 1 :=
      hκcont.eventually (gt_mem_nhds (by rw [hκ0]; norm_num))
    have a3 : ∀ᶠ r in 𝓝 (0 : ℝ), r < G.cmax := gt_mem_nhds G.cmax_pos
    have b : ∀ᶠ r in 𝓝[>] (0 : ℝ), ψ r < W0 + d / 2 ∧ G.kappa r < 1 ∧ r < G.cmax :=
      nhdsWithin_le_nhds (a1.and (a2.and a3))
    exact b.and self_mem_nhdsWithin
  obtain ⟨r, ⟨hrψ, hrκ, hrcmax⟩, hrpos⟩ := hevr.exists
  have hrpos' : (0 : ℝ) < r := hrpos
  -- noise thresholds
  obtain ⟨ς2, hς2, HL⟩ := ReputationExit.nash_survival_risk_dominant G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hc0pos hη1pos'
  obtain ⟨ς3, hς3, HU0⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hc0pos one_pos
  obtain ⟨ς4, hς4, HUr⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hrpos' hrpos'
  set ς0 : ℝ := min (min ς1 ς2) (min ς3 ς4) with hς0
  have hς0pos : 0 < ς0 := lt_min (lt_min hς1 hς2) (lt_min hς3 hς4)
  have hς0_1 : ς0 ≤ ς1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hς0_2 : ς0 ≤ ς2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hς0_3 : ς0 ≤ ς3 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hς0_4 : ς0 ≤ ς4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsurv0 : ∀ (ς : ℝ) (π : AttackProfile), 0 ≤ G.survivalProb ς π.1 := fun ς π =>
    integral_nonneg (fun θ => (hppos θ).le)
  -- key claim: small-noise commitment actions stay above r
  have claim : ∀ ς ∈ Ioo 0 ς0, ∀ c ∈ G.commitmentSet ς, r < c := by
    intro ς hς c hc
    have hςpos : 0 < ς := hς.1
    have hA : G.Assumption3 ς := hA3 ς ⟨hς.1, lt_of_lt_of_le hς.2 hς0_1⟩
    obtain ⟨cc, hcc, rfl⟩ := hc
    by_contra hcon
    push Not at hcon
    have hmem : (cc : ℝ) ∈ Icc 0 G.cmax := cc.2
    let c0' : (G.fullEnv ς).C := ⟨c0, ⟨hc0pos.le, hc0cmax⟩⟩
    have hstack := hcc c0'
    -- lower bound at c0
    have hlow : φ η1 ≤ (G.fullEnv ς).lowerResp 1 c0' := by
      obtain ⟨π, hπ⟩ := ReputationExit.regime_nash_nonempty G hςpos hA
        (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure c0')
      refine le_csInf ⟨_, π, hπ, rfl⟩ ?_
      rintro _ ⟨π', hπ', rfl⟩
      have hL := HL ς ⟨hςpos, lt_of_lt_of_le hς.2 hς0_2⟩ hA c0' rfl π' hπ'
      rw [tail_eq G.p hpi hp1] at hL
      have hπ'1 : π' ∈ G.nash ς (PMF.pure (⟨c0, rfl⟩ : ({c0} : Set ℝ))) := by
        rw [← nash_transfer G ς c0' (⟨c0, rfl⟩ : ({c0} : Set ℝ)) rfl]; exact hπ'
      have hU := HU0 ς ⟨hςpos, lt_of_lt_of_le hς.2 hς0_3⟩ hA
        (singleton_subset_iff.2 ⟨hc0pos.le, le_rfl⟩) _ π' hπ'1
      have hS1 : G.survivalProb ς π'.1 < 1 := lt_of_le_of_lt hU (hFlt _)
      show F (θ0 + η1) * (1 - k0) / (1 - F (θ0 + η1)) ≤
        G.survivalProb ς π'.1 * (1 - G.kappa c0) / (1 - 1 * G.survivalProb ς π'.1)
      rw [one_mul, div_le_div_iff₀ (by linarith) (by linarith)]
      have : 0 ≤ 1 - k0 := by linarith
      nlinarith [mul_nonneg this (sub_nonneg.2 hL)]
    -- upper bound at cc
    have hupp : (G.fullEnv ς).lowerResp 1 cc ≤ ψ r := by
      have hcc0 : 0 ≤ (cc : ℝ) := hmem.1
      have hκcc0 : 0 ≤ G.kappa cc := by
        rw [← hκ0]
        exact hκm.monotoneOn ⟨le_rfl, G.cmax_pos.le⟩ hmem hcc0
      have hκcc1 : G.kappa cc < 1 :=
        lt_of_le_of_lt (hκm.monotoneOn hmem ⟨hrpos'.le, hrcmax.le⟩ hcon) hrκ
      have bound : ∀ π ∈ G.nash ς (PMF.pure cc),
          0 ≤ (G.fullEnv ς).repeatedValue 1 π cc ∧ (G.fullEnv ς).repeatedValue 1 π cc ≤ ψ r := by
        intro π hπ
        have hπ1 : π ∈ G.nash ς (PMF.pure (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ))) := by
          rw [← nash_transfer G ς cc (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ)) rfl]; exact hπ
        have hU := HUr ς ⟨hςpos, lt_of_lt_of_le hς.2 hς0_4⟩ hA
          (singleton_subset_iff.2 ⟨hcc0, hcon⟩) _ π hπ1
        have hS0 := hsurv0 ς π
        have hFr := hFlt (1 / (1 + r) - r)
        have hS1 : G.survivalProb ς π.1 < 1 := lt_of_le_of_lt hU hFr
        show 0 ≤ G.survivalProb ς π.1 * (1 - G.kappa cc) / (1 - 1 * G.survivalProb ς π.1) ∧
          G.survivalProb ς π.1 * (1 - G.kappa cc) / (1 - 1 * G.survivalProb ς π.1) ≤
            F (1 / (1 + r) - r) / (1 - F (1 / (1 + r) - r))
        rw [one_mul]
        refine ⟨div_nonneg (mul_nonneg hS0 (by linarith)) (by linarith), ?_⟩
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [mul_nonneg hS0 (sub_nonneg.2 hU), mul_nonneg hS0 hκcc0,
          mul_nonneg (mul_nonneg hS0 hκcc0) (sub_nonneg.2 hFr.le)]
      obtain ⟨π, hπ⟩ := ReputationExit.regime_nash_nonempty G hςpos hA
        (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure cc)
      have hbdd : BddBelow ((fun π => (G.fullEnv ς).repeatedValue 1 π cc) '' (G.fullEnv ς).resp (PMF.pure cc)) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨π', hπ', rfl⟩
        exact (bound π' hπ').1
      exact le_trans (csInf_le hbdd ⟨π, hπ, rfl⟩) (bound π hπ).2
    linarith
  have hev : ∀ (ςn cn : ℕ → ℝ), Tendsto ςn atTop (𝓝[>] 0) →
      (∀ k, cn k ∈ G.commitmentSet (ςn k)) → ∀ᶠ k in atTop, r < cn k := by
    intro ςn cn hςn hcn
    have h1 : ∀ᶠ k in atTop, ςn k ∈ Ioo 0 ς0 := hςn.eventually (Ioo_mem_nhdsGT hς0pos)
    exact h1.mono fun k hk => claim _ hk _ (hcn k)
  have hge : ∀ c ∈ G.cstarZero, r ≤ c := by
    rintro c ⟨ςn, cn, hςn, hcn, hlim⟩
    exact ge_of_tendsto hlim ((hev ςn cn hςn hcn).mono fun k hk => hk.le)
  refine ⟨fun c hc h0 => ?_, r, hrpos', hge⟩
  have := hge c hc
  rw [h0] at this
  linarith

end ReputationExit.FN22CAux



namespace ReputationExit.CSN0Aux

open ReputationExit ReputationExit.FN22CAux MeasureTheory Set Filter Topology

theorem low_cost_dominated (G : RegimeGame) (hκ : G.CostStanding) (hκ' : HasDerivAt G.kappa 0 0)
    (ς1 : ℝ) (hς1 : 0 < ς1) (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς) :
    ∃ r > 0, ∃ c0 : ℝ, r < c0 ∧ c0 ≤ G.cmax ∧ ∃ ς0 > 0, ∀ ς ∈ Ioo 0 ς0,
      ∀ cc c0' : (G.fullEnv ς).C, (cc : ℝ) ≤ r → (c0' : ℝ) = c0 →
        (G.fullEnv ς).lowerResp 1 cc < (G.fullEnv ς).lowerResp 1 c0' := by
  obtain ⟨_, hκm, hκ0, _⟩ := hκ
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, hp1, -⟩ :=
    hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  set F : ℝ → ℝ := fun t => ∫ θ in Ici t, G.p θ with hF
  have hFlt : ∀ t, F t < 1 := fun t => tail_lt_one G.p hpc hppos hpi hp1 t
  have hF0 : ∀ t, 0 ≤ F t := fun t =>
    setIntegral_nonneg measurableSet_Ici (fun x _ => (hppos x).le)
  have hFc : Continuous F := tail_cont G.p hpc hpi
  obtain ⟨-, ε, hε, hW⟩ := ReputationExit.footnote_22_limit_value_increasing G.p G.kappa hpc hpi
    (hppos 1) (hFlt 1) hκ0 hκ'
  set W0 : ℝ := F 1 / (1 - F 1) with hW0
  have hW0nn : 0 ≤ W0 := div_nonneg (hF0 1) (by linarith [hFlt 1])
  set c0 : ℝ := min (ε / 2) (G.cmax / 2) with hc0
  have hc0pos : 0 < c0 := lt_min (by linarith) (by linarith [G.cmax_pos])
  have hc0ε : c0 < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hc0cmax : c0 ≤ G.cmax := le_trans (min_le_right _ _) (by linarith [G.cmax_pos])
  set θ0 : ℝ := 1 / (1 + c0) with hθ0
  set k0 : ℝ := G.kappa c0 with hk0
  set W1 : ℝ := F θ0 * (1 - k0) / (1 - F θ0) with hW1
  have hW01 : W0 < W1 := by
    have h := hW c0 ⟨hc0pos, hc0ε⟩
    have e1 : (1 : ℝ) / (1 + 0) = 1 := by norm_num
    simp only [e1, hκ0, sub_zero, mul_one] at h
    exact h
  have hk01 : k0 < 1 := by
    by_contra hcon
    push Not at hcon
    have : W1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hF0 θ0) (by linarith)) (by linarith [hFlt θ0])
    linarith
  set d : ℝ := W1 - W0 with hd
  have hdpos : 0 < d := by linarith
  -- lower parameter η1
  set φ : ℝ → ℝ := fun η => F (θ0 + η) * (1 - k0) / (1 - F (θ0 + η)) with hφ
  have hφc : ContinuousAt φ 0 := by
    have h1 : ContinuousAt (fun η : ℝ => F (θ0 + η)) 0 :=
      (hFc.comp (continuous_const.add continuous_id)).continuousAt
    exact (h1.mul continuousAt_const).div (continuousAt_const.sub h1)
      (by simp only [add_zero]; linarith [hFlt θ0])
  have hφ0 : φ 0 = W1 := by simp only [hφ, add_zero, hW1]
  have hevφ : ∀ᶠ η in 𝓝[>] (0 : ℝ), W0 + d / 2 < φ η := by
    have : ∀ᶠ η in 𝓝 (0 : ℝ), W0 + d / 2 < φ η :=
      hφc.eventually (lt_mem_nhds (by rw [hφ0]; linarith))
    exact nhdsWithin_le_nhds this
  obtain ⟨η1, hη1φ, hη1pos⟩ := (hevφ.and self_mem_nhdsWithin).exists
  have hη1pos' : (0 : ℝ) < η1 := hη1pos
  -- upper parameter r
  set ψ : ℝ → ℝ := fun r => F (1 / (1 + r) - r) / (1 - F (1 / (1 + r) - r)) with hψ
  have hψc : ContinuousAt ψ 0 := by
    have h0 : ContinuousAt (fun r : ℝ => 1 / (1 + r) - r) 0 :=
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)).sub
        continuousAt_id
    have h1 : ContinuousAt (fun r : ℝ => F (1 / (1 + r) - r)) 0 :=
      hFc.continuousAt.comp h0
    exact h1.div (continuousAt_const.sub h1) (by
      have e : (1 : ℝ) / (1 + 0) - 0 = 1 := by norm_num
      simp only [e]; linarith [hFlt 1])
  have hψ0 : ψ 0 = W0 := by
    have e : (1 : ℝ) / (1 + 0) - 0 = 1 := by norm_num
    simp only [hψ, e, hW0]
  have hκcont : ContinuousAt G.kappa 0 := hκ'.continuousAt
  have hevr : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (ψ r < W0 + d / 2 ∧ G.kappa r < 1 ∧ r < G.cmax ∧ r < c0) ∧ 0 < r := by
    have a1 : ∀ᶠ r in 𝓝 (0 : ℝ), ψ r < W0 + d / 2 :=
      hψc.eventually (gt_mem_nhds (by rw [hψ0]; linarith))
    have a2 : ∀ᶠ r in 𝓝 (0 : ℝ), G.kappa r < 1 :=
      hκcont.eventually (gt_mem_nhds (by rw [hκ0]; norm_num))
    have a3 : ∀ᶠ r in 𝓝 (0 : ℝ), r < G.cmax := gt_mem_nhds G.cmax_pos
    have a4 : ∀ᶠ r in 𝓝 (0 : ℝ), r < c0 := gt_mem_nhds hc0pos
    have b : ∀ᶠ r in 𝓝[>] (0 : ℝ), ψ r < W0 + d / 2 ∧ G.kappa r < 1 ∧ r < G.cmax ∧ r < c0 :=
      nhdsWithin_le_nhds (a1.and (a2.and (a3.and a4)))
    exact b.and self_mem_nhdsWithin
  obtain ⟨r, ⟨hrψ, hrκ, hrcmax, hrc0⟩, hrpos⟩ := hevr.exists
  have hrpos' : (0 : ℝ) < r := hrpos
  -- noise thresholds
  obtain ⟨ς2, hς2, HL⟩ := ReputationExit.nash_survival_risk_dominant G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hc0pos hη1pos'
  obtain ⟨ς3, hς3, HU0⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hc0pos one_pos
  obtain ⟨ς4, hς4, HUr⟩ := ReputationExit.nash_survival_upper G hqc hpc hqpos hppos hqb hpb
    hqi hq1 hpi hrpos' hrpos'
  set ς0 : ℝ := min (min ς1 ς2) (min ς3 ς4) with hς0
  have hς0pos : 0 < ς0 := lt_min (lt_min hς1 hς2) (lt_min hς3 hς4)
  have hς0_1 : ς0 ≤ ς1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hς0_2 : ς0 ≤ ς2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hς0_3 : ς0 ≤ ς3 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hς0_4 : ς0 ≤ ς4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsurv0 : ∀ (ς : ℝ) (π : AttackProfile), 0 ≤ G.survivalProb ς π.1 := fun ς π =>
    integral_nonneg (fun θ => (hppos θ).le)
  -- key claim: small-noise commitment actions stay above r
  refine ⟨r, hrpos', c0, hrc0, hc0cmax, ς0, hς0pos, ?_⟩
  intro ς hς cc c0'' hcon hc0''
  have hςpos : 0 < ς := hς.1
  have hA : G.Assumption3 ς := hA3 ς ⟨hς.1, lt_of_lt_of_le hς.2 hς0_1⟩
  have hmem : (cc : ℝ) ∈ Icc 0 G.cmax := cc.2
  have hc0eq : c0'' = (⟨c0, ⟨hc0pos.le, hc0cmax⟩⟩ : (G.fullEnv ς).C) := Subtype.ext hc0''
  subst hc0eq
  set c0' : (G.fullEnv ς).C := ⟨c0, ⟨hc0pos.le, hc0cmax⟩⟩ with hc0'def
  -- lower bound at c0
  have hlow : φ η1 ≤ (G.fullEnv ς).lowerResp 1 c0' := by
    obtain ⟨π, hπ⟩ := ReputationExit.regime_nash_nonempty G hςpos hA
      (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure c0')
    refine le_csInf ⟨_, π, hπ, rfl⟩ ?_
    rintro _ ⟨π', hπ', rfl⟩
    have hL := HL ς ⟨hςpos, lt_of_lt_of_le hς.2 hς0_2⟩ hA c0' rfl π' hπ'
    rw [tail_eq G.p hpi hp1] at hL
    have hπ'1 : π' ∈ G.nash ς (PMF.pure (⟨c0, rfl⟩ : ({c0} : Set ℝ))) := by
      rw [← nash_transfer G ς c0' (⟨c0, rfl⟩ : ({c0} : Set ℝ)) rfl]; exact hπ'
    have hU := HU0 ς ⟨hςpos, lt_of_lt_of_le hς.2 hς0_3⟩ hA
      (singleton_subset_iff.2 ⟨hc0pos.le, le_rfl⟩) _ π' hπ'1
    have hS1 : G.survivalProb ς π'.1 < 1 := lt_of_le_of_lt hU (hFlt _)
    show F (θ0 + η1) * (1 - k0) / (1 - F (θ0 + η1)) ≤
      G.survivalProb ς π'.1 * (1 - G.kappa c0) / (1 - 1 * G.survivalProb ς π'.1)
    rw [one_mul, div_le_div_iff₀ (by linarith) (by linarith)]
    have : 0 ≤ 1 - k0 := by linarith
    nlinarith [mul_nonneg this (sub_nonneg.2 hL)]
  -- upper bound at cc
  have hupp : (G.fullEnv ς).lowerResp 1 cc ≤ ψ r := by
    have hcc0 : 0 ≤ (cc : ℝ) := hmem.1
    have hκcc0 : 0 ≤ G.kappa cc := by
      rw [← hκ0]
      exact hκm.monotoneOn ⟨le_rfl, G.cmax_pos.le⟩ hmem hcc0
    have hκcc1 : G.kappa cc < 1 :=
      lt_of_le_of_lt (hκm.monotoneOn hmem ⟨hrpos'.le, hrcmax.le⟩ hcon) hrκ
    have bound : ∀ π ∈ G.nash ς (PMF.pure cc),
        0 ≤ (G.fullEnv ς).repeatedValue 1 π cc ∧ (G.fullEnv ς).repeatedValue 1 π cc ≤ ψ r := by
      intro π hπ
      have hπ1 : π ∈ G.nash ς (PMF.pure (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ))) := by
        rw [← nash_transfer G ς cc (⟨cc, rfl⟩ : ({(cc : ℝ)} : Set ℝ)) rfl]; exact hπ
      have hU := HUr ς ⟨hςpos, lt_of_lt_of_le hς.2 hς0_4⟩ hA
        (singleton_subset_iff.2 ⟨hcc0, hcon⟩) _ π hπ1
      have hS0 := hsurv0 ς π
      have hFr := hFlt (1 / (1 + r) - r)
      have hS1 : G.survivalProb ς π.1 < 1 := lt_of_le_of_lt hU hFr
      show 0 ≤ G.survivalProb ς π.1 * (1 - G.kappa cc) / (1 - 1 * G.survivalProb ς π.1) ∧
        G.survivalProb ς π.1 * (1 - G.kappa cc) / (1 - 1 * G.survivalProb ς π.1) ≤
          F (1 / (1 + r) - r) / (1 - F (1 / (1 + r) - r))
      rw [one_mul]
      refine ⟨div_nonneg (mul_nonneg hS0 (by linarith)) (by linarith), ?_⟩
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg hS0 (sub_nonneg.2 hU), mul_nonneg hS0 hκcc0,
        mul_nonneg (mul_nonneg hS0 hκcc0) (sub_nonneg.2 hFr.le)]
    obtain ⟨π, hπ⟩ := ReputationExit.regime_nash_nonempty G hςpos hA
      (C := Icc 0 G.cmax) (cs := G.cmax) subset_rfl (PMF.pure cc)
    have hbdd : BddBelow ((fun π => (G.fullEnv ς).repeatedValue 1 π cc) '' (G.fullEnv ς).resp (PMF.pure cc)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨π', hπ', rfl⟩
      exact (bound π' hπ').1
    exact le_trans (csInf_le hbdd ⟨π, hπ, rfl⟩) (bound π hπ).2
  linarith

end ReputationExit.CSN0Aux


/-! # Nonempty commitment sets from single crossing on a band of costs -/

namespace ReputationExit.QA

open ReputationExit MeasureTheory Set Filter Topology

/-- **Commitment sets are nonempty wherever single crossing holds on `[r, cmax]`.** -/
theorem nonempty_of_crossing (G : RegimeGame) (hκG : G.CostStanding) (hκ' : HasDerivAt G.kappa 0 0)
    (ς1 : ℝ) (hς1 : 0 < ς1) (hA3 : ∀ ς ∈ Set.Ioo (0 : ℝ) ς1, G.Assumption3 ς)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) :
    ∃ r > 0, r ≤ G.cmax ∧ ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0,
      (∀ c ∈ Icc r G.cmax, ∃ xs : ℝ,
        (∀ y < xs, 0 < G.gain ς c (RegimeGame.cutoff y).1 y) ∧
        (∀ y, xs < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0)) →
      (G.commitmentSet ς).Nonempty := by
  obtain ⟨r, hr, c0, hrc0, hc0m, ςa, hςa, Hlow⟩ :=
    ReputationExit.CSN0Aux.low_cost_dominated G hκG hκ' ς1 hς1 hA3
  have hrm : r ≤ G.cmax := hrc0.le.trans hc0m
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, -⟩ := hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  obtain ⟨ςb, hςb, Hdom⟩ := ReputationExit.signal_dominance_small_noise G hqc hpc hqpos hppos
    hqb hpb hqi hq1 hpi hr hrm
  refine ⟨r, hr, hrm, min (min ςa ςb) ς1, lt_min (lt_min hςa hςb) hς1, ?_⟩
  intro ς hς hcross
  have hςpos : 0 < ς := hς.1
  have hςa' : ς < ςa := lt_of_lt_of_le hς.2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hςb' : ς < ςb := lt_of_lt_of_le hς.2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hς1' : ς < ς1 := lt_of_lt_of_le hς.2 (min_le_right _ _)
  have hA := hA3 ς ⟨hςpos, hς1'⟩
  refine ReputationExit.commitment_set_nonempty_of_band_crossing G hκG hςpos hA hvar hr hrm le_rfl
    (fun c hc => Hdom ς ⟨hςpos, hςb'⟩ hA c hc) hcross ?_
  intro d hd
  have hdmem : (d : ℝ) ∈ Icc 0 G.cmax := d.2
  have hdr : (d : ℝ) ≤ r := by
    by_contra h; push Not at h; exact hd ⟨h.le, hdmem.2⟩
  let e : (G.fullEnv ς).C := ⟨c0, ⟨(hr.trans hrc0).le, hc0m⟩⟩
  exact ⟨e, ⟨hrc0.le, hc0m⟩, (Hlow ς ⟨hςpos, hςa'⟩ d e hdr rfl).le⟩

end ReputationExit.QA


/-! # A kinked cost makes `c = 1` the unique maximizer of the limit value

`W₀(c) = F(c)(1 - κ(c)) / (1 - F(c))` with `F(c) = P(θ ≥ 1/(1+c))`.  For the cost
`κ(c) = κ₁ c²` on `[0,1]` and `κ(c) = κ₁ + B (c - 1)` beyond, `c = 1` is the unique maximizer
on `[0, cmax]` as soon as `κ₁` is small and `B` is large relative to simple bounds on the prior. -/

namespace ReputationExit.HM

open MeasureTheory Set Filter Topology Real

noncomputable section

/-- The kinked cost. -/
def kink (κ1 B : ℝ) (c : ℝ) : ℝ := κ1 * min c 1 ^ 2 + B * max (c - 1) 0

section integrals
variable {p : ℝ → ℝ} (hpi : Integrable p) (hp0 : ∀ θ, 0 ≤ p θ) (hp1 : ∫ θ, p θ = 1)
include hpi hp1

lemma Ici_eq (x : ℝ) : ∫ θ in Ici x, p θ = 1 - ∫ θ in Iio x, p θ := by
  have h := integral_add_compl (μ := volume) (measurableSet_Iio (a := x)) hpi
  rw [compl_Iio, hp1] at h
  linarith

omit hp1 in
lemma Iio_split {a b : ℝ} (hab : a ≤ b) :
    ∫ θ in Iio b, p θ = (∫ θ in Iio a, p θ) + ∫ θ in Ico a b, p θ := by
  have hd : Disjoint (Iio a) (Ico a b) :=
    Set.disjoint_left.2 fun x hx hy => lt_irrefl _ (lt_of_lt_of_le (mem_Iio.1 hx) hy.1)
  rw [← Iio_union_Ico_eq_Iio hab, setIntegral_union hd measurableSet_Ico
    hpi.integrableOn hpi.integrableOn]

end integrals

lemma Ico_lower {p : ℝ → ℝ} (hpi : Integrable p) {a b m : ℝ} (hab : a ≤ b)
    (hm : ∀ θ ∈ Ico a b, m ≤ p θ) : m * (b - a) ≤ ∫ θ in Ico a b, p θ := by
  have := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Ico
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) hm hpi.integrableOn
  rwa [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)] at this

lemma Ico_upper {p : ℝ → ℝ} (hpi : Integrable p) {a b M : ℝ} (hab : a ≤ b)
    (hM : ∀ θ ∈ Ico a b, p θ ≤ M) : ∫ θ in Ico a b, p θ ≤ M * (b - a) := by
  have hfin : volume (Ico a b) ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have := setIntegral_mono_on hpi.integrableOn (integrableOn_const hfin) measurableSet_Ico hM
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
    ENNReal.toReal_ofReal (by linarith)] at this
  linarith

set_option maxHeartbeats 1000000 in
/-- Algebra for costs below the kink. -/
lemma alg_lo {G0 Gx U m κ1 c : ℝ} (hG0 : 0 < G0) (hGU : G0 ≤ U) (hU : U ≤ 1 / 2)
    (hm : 0 < m) (hκ1 : 0 < κ1) (hκ1h : κ1 ≤ 1 / 2) (hκm : 16 * κ1 * U < m)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hGx : G0 + m * ((1 - c) / 4) ≤ Gx) (hGx1 : Gx ≤ 1) :
    (1 - Gx) * (1 - κ1 * c ^ 2) / Gx < (1 - G0) * (1 - κ1) / G0 := by
  have hGxp : 0 < Gx := by nlinarith
  rw [div_lt_div_iff₀ hGxp hG0]
  have h1c : 0 < 1 - c := by linarith
  have hk : 0 < 1 - κ1 * c ^ 2 := by nlinarith
  -- (1 - Gx) ≤ (1 - G0)
  have hF : 1 - Gx ≤ 1 - G0 := by nlinarith
  have hF0 : 0 ≤ 1 - Gx := by linarith
  have step1 : (1 - Gx) * (1 - κ1 * c ^ 2) * G0 ≤ (1 - G0) * (1 - κ1 * c ^ 2) * G0 := by
    apply mul_le_mul_of_nonneg_right _ hG0.le
    exact mul_le_mul_of_nonneg_right hF hk.le
  have key : (1 - κ1 * c ^ 2) * G0 < (1 - κ1) * Gx := by
    have e1 : (1 - κ1 * c ^ 2) * G0 = (1 - κ1) * G0 + κ1 * (1 - c) * (1 + c) * G0 := by ring
    have h2 : κ1 * (1 - c) * (1 + c) * G0 ≤ κ1 * (1 - c) * 2 * U := by
      have : (1 + c) * G0 ≤ 2 * U := by nlinarith
      have hk1 : 0 ≤ κ1 * (1 - c) := by positivity
      nlinarith
    have h3 : κ1 * (1 - c) * 2 * U < (1 - κ1) * (m * ((1 - c) / 4)) := by
      have : κ1 * 2 * U < (1 - κ1) * (m / 4) := by nlinarith
      nlinarith
    have h4 : (1 - κ1) * (G0 + m * ((1 - c) / 4)) ≤ (1 - κ1) * Gx :=
      mul_le_mul_of_nonneg_left hGx (by linarith)
    nlinarith
  have hF1 : 0 < 1 - G0 := by linarith
  calc (1 - Gx) * (1 - κ1 * c ^ 2) * G0 ≤ (1 - G0) * ((1 - κ1 * c ^ 2) * G0) := by nlinarith
    _ < (1 - G0) * ((1 - κ1) * Gx) := mul_lt_mul_of_pos_left key hF1
    _ = (1 - G0) * (1 - κ1) * Gx := by ring

set_option maxHeartbeats 1000000 in
/-- Algebra for costs above the kink. -/
lemma alg_hi {G0 Gx I L M U κ1 B δ cm : ℝ} (hL : 0 < L) (hLG : L ≤ Gx) (hGU : G0 ≤ U)
    (hU : U ≤ 1 / 2) (hM : 0 ≤ M) (hκ1 : 0 < κ1) (hκ1h : κ1 ≤ 1 / 2)
    (hδ : 0 < δ) (hδc : δ ≤ cm) (hI0 : 0 ≤ I) (hI : I ≤ M * (δ / 4)) (hGx : G0 = Gx + I)
    (hB : M / 2 + M / (4 * L) + M ^ 2 * cm / (8 * L) < B) :
    (1 - Gx) * (1 - (κ1 + B * δ)) / Gx < (1 - G0) * (1 - κ1) / G0 := by
  have hGx0 : 0 < Gx := by linarith
  have hG0 : 0 < G0 := by linarith
  have hF1 : 1 / 2 ≤ 1 - G0 := by linarith
  have hrhs : 0 < (1 - G0) * (1 - κ1) / G0 := by
    apply div_pos _ hG0; apply mul_pos <;> linarith
  by_cases hneg : 1 - (κ1 + B * δ) ≤ 0
  · have : (1 - Gx) * (1 - (κ1 + B * δ)) / Gx ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hGx0.le
      apply mul_nonpos_of_nonneg_of_nonpos _ hneg
      linarith
    linarith
  push Not at hneg
  set k := 1 - (κ1 + B * δ) with hk
  -- bounds
  have hMd : 0 ≤ M * (δ / 4) := by positivity
  have hnum : 1 - Gx ≤ (1 - G0) * (1 + M * (δ / 2)) := by
    have : 1 - Gx = (1 - G0) + I := by linarith
    rw [this]
    have : I ≤ (1 - G0) * (M * (δ / 2)) := by nlinarith
    nlinarith
  have hden : G0 ≤ Gx * (1 + M * (δ / 4) / L) := by
    have : I ≤ Gx * (M * (δ / 4) / L) := by
      have h1 : M * (δ / 4) / L * L = M * (δ / 4) := by field_simp
      have h2 : M * (δ / 4) ≤ Gx * (M * (δ / 4) / L) := by
        calc M * (δ / 4) = M * (δ / 4) / L * L := h1.symm
          _ ≤ M * (δ / 4) / L * Gx := mul_le_mul_of_nonneg_left hLG (by positivity)
          _ = Gx * (M * (δ / 4) / L) := by ring
      linarith
    nlinarith
  -- the product of the two factors
  set α := M / 2 + M / (4 * L) + M ^ 2 * cm / (8 * L) with hα
  have hα0 : 0 ≤ α := by
    have hcm : 0 ≤ cm := by linarith
    simp only [hα]; positivity
  have hprod : (1 + M * (δ / 2)) * (1 + M * (δ / 4) / L) ≤ 1 + δ * α := by
    have e : (1 + M * (δ / 2)) * (1 + M * (δ / 4) / L) =
        1 + δ * (M / 2 + M / (4 * L)) + δ * (δ * (M ^ 2 / (8 * L))) := by field_simp; ring
    rw [e]
    have : δ * (M ^ 2 / (8 * L)) ≤ M ^ 2 * cm / (8 * L) := by
      rw [mul_div_assoc']; apply div_le_div_of_nonneg_right _ (by positivity)
      have := sq_nonneg M; nlinarith
    have : δ * (δ * (M ^ 2 / (8 * L))) ≤ δ * (M ^ 2 * cm / (8 * L)) :=
      mul_le_mul_of_nonneg_left this hδ.le
    simp only [hα]; nlinarith
  have hfin : (1 + δ * α) * k < 1 - κ1 := by
    have : (1 + δ * α) * k = (1 - κ1) + δ * (α * (1 - κ1) - B) - α * B * δ ^ 2 := by
      simp only [hk]; ring
    rw [this]
    have h1 : α * (1 - κ1) - B < 0 := by nlinarith
    have h2 : 0 ≤ α * B * δ ^ 2 := by
      have : 0 < B := by linarith
      positivity
    nlinarith
  rw [div_lt_div_iff₀ hGx0 hG0]
  have hk0 : 0 < k := hneg
  calc (1 - Gx) * k * G0 ≤ ((1 - G0) * (1 + M * (δ / 2))) * k * (Gx * (1 + M * (δ / 4) / L)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hnum hk0.le) hden hG0.le
        apply mul_nonneg _ hk0.le; nlinarith
    _ = (1 - G0) * Gx * ((1 + M * (δ / 2)) * (1 + M * (δ / 4) / L) * k) := by ring
    _ ≤ (1 - G0) * Gx * ((1 + δ * α) * k) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod hk0.le)
        apply mul_nonneg <;> linarith
    _ < (1 - G0) * Gx * (1 - κ1) := by
        apply mul_lt_mul_of_pos_left hfin; apply mul_pos <;> linarith
    _ = (1 - G0) * (1 - κ1) * Gx := by ring

set_option maxHeartbeats 1000000 in
/-- **The kinked cost has the unique maximizer `c = 1`.** -/
theorem kink_unique_max {p : ℝ → ℝ} (hpi : Integrable p) (hp0 : ∀ θ, 0 ≤ p θ) (hp1 : ∫ θ, p θ = 1)
    {cmax κ1 B m M U L : ℝ} (hcmax : 1 < cmax) (hκ1 : 0 < κ1) (hκ1h : κ1 ≤ 1 / 2)
    (hκm : 16 * κ1 * U < m) (hm0 : 0 < m) (hm : ∀ θ ∈ Icc (1 / 2 : ℝ) 1, m ≤ p θ)
    (hM0 : 0 ≤ M) (hM : ∀ θ ∈ Icc (1 / (1 + cmax)) (1 / 2 : ℝ), p θ ≤ M)
    (hU : ∫ θ in Iio (1 / 2 : ℝ), p θ ≤ U) (hUh : U ≤ 1 / 2)
    (hL0 : 0 < L) (hL : L ≤ ∫ θ in Iio (1 / (1 + cmax)), p θ)
    (hB : M / 2 + M / (4 * L) + M ^ 2 * (cmax - 1) / (8 * L) < B) :
    ∀ c ∈ Icc 0 cmax, c ≠ 1 →
      (∫ θ in Ici (1 / (1 + c)), p θ) * (1 - kink κ1 B c) / (1 - ∫ θ in Ici (1 / (1 + c)), p θ) <
        (∫ θ in Ici (1 / (1 + 1 : ℝ)), p θ) * (1 - kink κ1 B 1) /
          (1 - ∫ θ in Ici (1 / (1 + 1 : ℝ)), p θ) := by
  intro c hc hc1
  have hxm : (1 : ℝ) / (1 + cmax) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h12 : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
  rw [Ici_eq hpi hp1, Ici_eq hpi hp1, h12, sub_sub_cancel, sub_sub_cancel]
  have hk1 : kink κ1 B 1 = κ1 := by unfold kink; norm_num
  rw [hk1]
  set G0 := ∫ θ in Iio (1 / 2 : ℝ), p θ with hG0
  have hIco_nonneg : ∀ a b : ℝ, 0 ≤ ∫ θ in Ico a b, p θ := fun a b =>
    setIntegral_nonneg measurableSet_Ico fun θ _ => hp0 θ
  have hG0L : L ≤ G0 := by
    have := Iio_split hpi hxm (p := p)
    have := hIco_nonneg (1 / (1 + cmax)) (1 / 2)
    rw [hG0]; linarith
  have hG0pos : 0 < G0 := by linarith
  have hGU : G0 ≤ U := hU
  rcases lt_or_gt_of_ne hc1 with hlt | hgt
  · -- below the kink
    have hkc : kink κ1 B c = κ1 * c ^ 2 := by
      unfold kink; rw [min_eq_left hlt.le, max_eq_right (by linarith)]; ring
    rw [hkc]
    have hx1 : (1 : ℝ) / 2 ≤ 1 / (1 + c) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith [hc.1])]; linarith
    have hx2 : 1 / (1 + c) ≤ (1 : ℝ) := by
      rw [div_le_one (by linarith [hc.1])]; linarith [hc.1]
    have hsplit := Iio_split hpi hx1 (p := p)
    have hlow := Ico_lower hpi hx1 (m := m) fun θ hθ => hm θ ⟨hθ.1, hθ.2.le.trans hx2⟩
    have hd : (1 - c) / 4 ≤ 1 / (1 + c) - 1 / 2 := by
      rw [div_sub_div _ _ (by linarith [hc.1]) (by norm_num), le_div_iff₀ (by nlinarith [hc.1])]
      nlinarith [hc.1]
    have hGx : G0 + m * ((1 - c) / 4) ≤ ∫ θ in Iio (1 / (1 + c)), p θ := by
      rw [hsplit]; nlinarith
    have hGx1 : ∫ θ in Iio (1 / (1 + c)), p θ ≤ 1 := by
      rw [← hp1]; exact setIntegral_le_integral hpi (Eventually.of_forall hp0)
    exact alg_lo hG0pos hGU hUh hm0 hκ1 hκ1h hκm hc.1 hlt hGx hGx1
  · -- above the kink
    have hkc : kink κ1 B c = κ1 + B * (c - 1) := by
      unfold kink; rw [min_eq_right hgt.le, max_eq_left (by linarith)]; ring
    rw [hkc]
    have hx1 : 1 / (1 + c) ≤ (1 : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hx0 : 1 / (1 + cmax) ≤ 1 / (1 + c) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith [hc.2]
    have hsplit := Iio_split hpi hx1 (p := p)
    have hsplit2 := Iio_split hpi hx0 (p := p)
    have hup := Ico_upper hpi hx1 (M := M) fun θ hθ => hM θ ⟨hx0.trans hθ.1, hθ.2.le⟩
    have hd : 1 / 2 - 1 / (1 + c) ≤ (c - 1) / 4 := by
      rw [div_sub_div _ _ (by norm_num) (by linarith), div_le_div_iff₀ (by nlinarith) (by norm_num)]
      nlinarith
    have hI : ∫ θ in Ico (1 / (1 + c)) (1 / 2 : ℝ), p θ ≤ M * ((c - 1) / 4) :=
      hup.trans (mul_le_mul_of_nonneg_left hd hM0)
    have hLG : L ≤ ∫ θ in Iio (1 / (1 + c)), p θ := by
      have := hIco_nonneg (1 / (1 + cmax)) (1 / (1 + c)); linarith
    exact alg_hi hL0 hLG hGU hUh hM0 hκ1 hκ1h (by linarith) (by linarith [hc.2])
      (hIco_nonneg _ _) hI hsplit hB

end

end ReputationExit.HM


/-! # The kinked cost pins the limit commitment action at `c = 1` -/

namespace ReputationExit.HM

open MeasureTheory Set Filter Topology Real

noncomputable section

lemma kink_cont (κ1 B : ℝ) : Continuous (kink κ1 B) := by
  unfold kink; fun_prop

lemma kink_zero (κ1 B : ℝ) : kink κ1 B 0 = 0 := by unfold kink; norm_num

lemma kink_one (κ1 B : ℝ) : kink κ1 B 1 = κ1 := by unfold kink; norm_num

lemma kink_strictMonoOn {κ1 B : ℝ} (hκ1 : 0 < κ1) (hB : 0 < B) :
    StrictMonoOn (kink κ1 B) (Ici 0) := by
  intro a ha b hb hab
  have ha0 : (0 : ℝ) ≤ a := ha
  unfold kink
  have h1 : min a 1 ≤ min b 1 := min_le_min_right 1 hab.le
  have h2 : max (a - 1) 0 ≤ max (b - 1) 0 := max_le_max_right 0 (by linarith)
  have h0 : 0 ≤ min a 1 := le_min ha0 zero_le_one
  have hsq : min a 1 ^ 2 ≤ min b 1 ^ 2 := pow_le_pow_left₀ h0 h1 2
  rcases le_or_gt b 1 with hb1 | hb1
  · rw [min_eq_left (hab.le.trans hb1), min_eq_left hb1]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    have : a ^ 2 < b ^ 2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left this hκ1]
  · have : max (a - 1) 0 < max (b - 1) 0 := by
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ b - 1)]
      rcases le_or_gt a 1 with ha1 | ha1
      · rw [max_eq_right (by linarith)]; linarith
      · rw [max_eq_left (by linarith)]; linarith
    nlinarith

lemma kink_deriv_zero (κ1 B : ℝ) : HasDerivAt (kink κ1 B) 0 0 := by
  have h : HasDerivAt (fun c : ℝ => κ1 * c ^ 2) 0 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul κ1
    simpa using this
  apply h.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)] with c hc
  unfold kink
  rw [min_eq_left (le_of_lt hc), max_eq_right (by linarith [mem_Iio.1 hc])]
  ring

/-- **Kinked cost: the commitment actions converge to `1`.** -/
theorem kink_commitment (G : RegimeGame) {κ1 B : ℝ} (hk : G.kappa = kink κ1 B)
    (hcmax : 1 < G.cmax) (hκ1 : 0 < κ1) (hκ1h : κ1 ≤ 1 / 2) (hcost : 1 < κ1 + B * (G.cmax - 1))
    (ς1 : ℝ) (hς1 : 0 < ς1) (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς)
    {m M U L : ℝ} (hκm : 16 * κ1 * U < m) (hm0 : 0 < m)
    (hm : ∀ θ ∈ Icc (1 / 2 : ℝ) 1, m ≤ G.p θ)
    (hM0 : 0 ≤ M) (hM : ∀ θ ∈ Icc (1 / (1 + G.cmax)) (1 / 2 : ℝ), G.p θ ≤ M)
    (hU : ∫ θ in Iio (1 / 2 : ℝ), G.p θ ≤ U) (hUh : U ≤ 1 / 2)
    (hL0 : 0 < L) (hL : L ≤ ∫ θ in Iio (1 / (1 + G.cmax)), G.p θ)
    (hB : M / 2 + M / (4 * L) + M ^ 2 * (G.cmax - 1) / (8 * L) < B) :
    G.CostStanding ∧ HasDerivAt G.kappa 0 0 ∧ G.kappa 1 < 1 ∧ G.cstarZero ⊆ {1} ∧
      ∀ ε > 0, ∃ ς0 > 0, ∀ ς ∈ Set.Ioo 0 ς0, ∀ c ∈ G.commitmentSet ς, |c - 1| < ε := by
  obtain ⟨-, -, -, hp0, -, -, -, -, hpi, hp1, -⟩ := hA3 (ς1 / 2) ⟨by linarith, by linarith⟩
  have hBpos : 0 < B := by
    have : 0 ≤ M / 2 + M / (4 * L) + M ^ 2 * (G.cmax - 1) / (8 * L) := by
      have : 0 ≤ G.cmax - 1 := by linarith
      positivity
    linarith
  have hcs : G.CostStanding := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hk]; exact (kink_cont κ1 B).continuousOn
    · rw [hk]; exact (kink_strictMonoOn hκ1 hBpos).mono fun x hx => hx.1
    · rw [hk]; exact kink_zero κ1 B
    · rw [hk]; unfold kink
      rw [min_eq_right hcmax.le, max_eq_left (by linarith)]; linarith
  refine ⟨hcs, by rw [hk]; exact kink_deriv_zero κ1 B, by rw [hk, kink_one]; linarith, ?_⟩
  have hmax := kink_unique_max hpi (fun θ => (hp0 θ).le) hp1 hcmax hκ1 hκ1h hκm hm0 hm hM0 hM hU hUh
    hL0 hL hB
  have h := ReputationExit.commitment_set_converges_unique_maximizer G hcs ς1 hς1 hA3 1
    (by rw [hk]; exact hmax) ⟨zero_le_one, hcmax.le⟩
  exact h

end

end ReputationExit.HM


/-! # FA1: the limit commitment action of the comb prior is `c = 1`

Along a sequence of noise levels `ςₙ → 0` sitting between the comb scales (so that the score of the
prior splits into a Lipschitz part and a part of small mass), single crossing holds on a band of
costs, hence the commitment sets `c*(ςₙ)` are nonempty; with the kinked cost they concentrate at
`1`, so `1 ∈ c*(0)`. -/

namespace ReputationExit.QA

open ReputationExit.CN ReputationExit.CW ReputationExit.HM MeasureTheory Set Filter Topology Real

noncomputable section

/-- Twice the tail mass of the wiggle derivatives beyond index `n`. -/
def OmN (A K : ℝ) (sc : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * ∑' k : ℕ, A * (16 + 4 * π * (K * exp (2 * ((k + n + 1 : ℕ) : ℝ)))) * sc (k + n)

/-- Lipschitz constant of the low part of the score. -/
def LamN (Lh A K : ℝ) (sc : ℕ → ℝ) (n : ℕ) : ℝ :=
  Lh + ∑ k ∈ Finset.range n, 2 * (A * (CL (Mf K (k + 1)) / sc k)) +
    (∑ k ∈ Finset.range n, 2 * Bk A K k) * (∑ k ∈ Finset.range n, 2 * Bk A K k)

/-- Sup bound of the low part of the score. -/
def TN (Sh A K : ℝ) (n : ℕ) : ℝ := Sh + ∑ k ∈ Finset.range n, 2 * Bk A K k

lemma exp_neg_inv_le {ε : ℝ} (hε : 0 < ε) : exp (-(1 / ε)) ≤ ε := by
  have h := add_one_le_exp (1 / ε)
  rw [exp_neg, inv_le_comm₀ (exp_pos _) hε]
  have : 1 / ε ≤ exp (1 / ε) := by linarith
  simpa [one_div] using this

theorem one_mem_cstarZero {a K A θs mu cmax : ℝ} (hcmax : 0 < cmax) (hcmax1 : 1 < cmax)
    {sc : ℕ → ℝ} {h h' hl : ℝ → ℝ} {Hb Lh Sh : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hς : ∀ k, 0 < sc k) (hsep : ∀ k, sc (k + 1) * (2 * k + 5) ≤ sc k) (hθ : θs ≤ mu)
    (hhd : ∀ t, HasDerivAt h (h' t) t) (hhpos : ∀ t, 0 < h t) (hhb : ∀ t, h t ≤ Hb)
    (hhi : Integrable h) (hl_eq : ∀ t, h' t = h t * hl t) (hlL : Lip hl Lh) (hlb : ∀ t, |hl t| ≤ Sh)
    {κ1 B : ℝ} (hκ1 : 0 < κ1) (hκ1h : κ1 ≤ 1 / 2) (hcost : 1 < κ1 + B * (cmax - 1))
    (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1,
      (⟨cmax, hcmax, kink κ1 B, mu, pr h A K θs mu sc, qtail a K⟩ : RegimeGame).Assumption3 ς)
    (hvar : Integrable (fun θ => (θ - mu) ^ 2 * pr h A K θs mu sc θ))
    {m M U L : ℝ} (hκm : 16 * κ1 * U < m) (hm0 : 0 < m)
    (hm : ∀ θ ∈ Icc (1 / 2 : ℝ) 1, m ≤ pr h A K θs mu sc θ)
    (hM0 : 0 ≤ M) (hM : ∀ θ ∈ Icc (1 / (1 + cmax)) (1 / 2 : ℝ), pr h A K θs mu sc θ ≤ M)
    (hU : ∫ θ in Iio (1 / 2 : ℝ), pr h A K θs mu sc θ ≤ U) (hUh : U ≤ 1 / 2)
    (hL0 : 0 < L) (hL : L ≤ ∫ θ in Iio (1 / (1 + cmax)), pr h A K θs mu sc θ)
    (hB : M / 2 + M / (4 * L) + M ^ 2 * (cmax - 1) / (8 * L) < B)
    (ςs : ℕ → ℝ) (hςs : ∀ n, 0 < ςs n)
    (hsumn : ∀ n : ℕ, Summable (fun k : ℕ =>
      A * (16 + 4 * π * (K * exp (2 * ((k + n + 1 : ℕ) : ℝ)))) * sc (k + n)))
    (hlim0 : Tendsto ςs atTop (𝓝 0))
    (hlimΩ : Tendsto (fun n => OmN A K sc n) atTop (𝓝 0))
    (hlimΩς : Tendsto (fun n => OmN A K sc n / ςs n) atTop (𝓝 0))
    (hlimΛ : Tendsto (fun n => LamN Lh A K sc n * ςs n) atTop (𝓝 0))
    (hlimT : Tendsto (fun n => TN Sh A K n * ςs n) atTop (𝓝 0)) :
    (1 : ℝ) ∈ (⟨cmax, hcmax, kink κ1 B, mu, pr h A K θs mu sc, qtail a K⟩ : RegimeGame).cstarZero := by
  set G : RegimeGame := ⟨cmax, hcmax, kink κ1 B, mu, pr h A K θs mu sc, qtail a K⟩ with hG
  obtain ⟨hκG, hκ', -, -, hconc⟩ := kink_commitment G (κ1 := κ1) (B := B) rfl hcmax1 hκ1 hκ1h hcost
    ς1 hς1 hA3 hκm hm0 hm hM0 hM hU hUh hL0 hL hB
  obtain ⟨r, hr, hrc, ς0, hς0, Hne⟩ := nonempty_of_crossing G hκG hκ' ς1 hς1 hA3 hvar
  -- the level constants
  have ha1 : 1 ≤ 1 + 2 * a := by linarith
  set Cst : ℝ := 2 / 3 * ((1 + 2 * a) / (1 / (4 * (1 + 2 * a)))) ^ 2 * exp (5 / 4) with hCst
  have hCst0 : 0 < Cst := by rw [hCst]; positivity
  set t0 : ℝ := min (r / (1 + r)) (1 / (1 + cmax)) with ht0
  have ht0pos : 0 < t0 := lt_min (by positivity) (by positivity)
  set ε : ℝ := t0 / (2 * Cst * exp 3) with hε
  have hεpos : 0 < ε := by positivity
  set E0 : ℝ := 4 / 3 * (1 / ε) with hE0
  have hE0pos : 0 ≤ E0 := by positivity
  have hE0exp : exp (-(3 / 4 * E0)) ≤ ε := by
    have : 3 / 4 * E0 = 1 / ε := by rw [hE0]; ring
    rw [this]; exact exp_neg_inv_le hεpos
  -- the level bound once `Ω ≤ 1`
  have hlev : ∀ Ω : ℝ, Ω ≤ 1 →
      2 / 3 * ((1 + 2 * a) / (1 / (4 * (1 + 2 * a)))) ^ 2 * exp (3 * Ω + 5 / 4) *
        exp (-(3 / 4 * E0)) < t0 := by
    intro Ω hΩ
    have h1 : exp (3 * Ω + 5 / 4) ≤ exp 3 * exp (5 / 4) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    have h2 : 2 / 3 * ((1 + 2 * a) / (1 / (4 * (1 + 2 * a)))) ^ 2 * exp (3 * Ω + 5 / 4) ≤
        Cst * exp 3 := by
      rw [hCst]
      have : 0 ≤ 2 / 3 * ((1 + 2 * a) / (1 / (4 * (1 + 2 * a)))) ^ 2 := by positivity
      nlinarith [exp_pos 3, exp_pos (5 / 4 : ℝ)]
    have h3 : 0 ≤ 2 / 3 * ((1 + 2 * a) / (1 / (4 * (1 + 2 * a)))) ^ 2 * exp (3 * Ω + 5 / 4) := by
      positivity
    calc 2 / 3 * ((1 + 2 * a) / (1 / (4 * (1 + 2 * a)))) ^ 2 * exp (3 * Ω + 5 / 4) *
          exp (-(3 / 4 * E0)) ≤ Cst * exp 3 * ε :=
          mul_le_mul h2 hE0exp (exp_pos _).le (by positivity)
      _ = t0 / 2 := by rw [hε]; field_simp
      _ < t0 := by linarith
  -- the cond quantity tends to zero
  have hf : Tendsto (fun n => ((1 + 2 * a) + ςs n) * (1 + 2 * a) * exp (OmN A K sc n + 2 * E0) *
      (15 * LamN Lh A K sc n * ςs n + OmN A K sc n / ςs n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ((1 + 2 * a) + ςs n) * (1 + 2 * a) * exp (OmN A K sc n + 2 * E0)) atTop
        (𝓝 (((1 + 2 * a) + 0) * (1 + 2 * a) * exp (0 + 2 * E0))) :=
      ((tendsto_const_nhds.add hlim0).mul tendsto_const_nhds).mul
        ((Real.continuous_exp.tendsto _).comp (hlimΩ.add tendsto_const_nhds))
    have h2 : Tendsto (fun n => 15 * LamN Lh A K sc n * ςs n + OmN A K sc n / ςs n) atTop
        (𝓝 (15 * 0 + 0)) := by
      have := (hlimΛ.const_mul 15).add hlimΩς
      refine this.congr (fun n => ?_)
      ring
    have := h1.mul h2
    simpa using this
  have hc1pos : (0 : ℝ) < 1 / (4 * (1 + 2 * a)) := by positivity
  have ev1 : ∀ᶠ n in atTop, ((1 + 2 * a) + ςs n) * (1 + 2 * a) * exp (OmN A K sc n + 2 * E0) *
      (15 * LamN Lh A K sc n * ςs n + OmN A K sc n / ςs n) < 1 / (4 * (1 + 2 * a)) :=
    hf.eventually (gt_mem_nhds hc1pos)
  have ev2 : ∀ᶠ n in atTop, OmN A K sc n ≤ 1 := hlimΩ.eventually (ge_mem_nhds one_pos)
  have ev3 : ∀ᶠ n in atTop, TN Sh A K n * ςs n ≤ 1 / 4 :=
    hlimT.eventually (ge_mem_nhds (by norm_num))
  have ev4 : ∀ᶠ n in atTop, ςs n < min ς0 ς1 := hlim0.eventually (gt_mem_nhds (lt_min hς0 hς1))
  -- nonempty commitment sets along the sequence
  have key : ∀ᶠ n in atTop, (G.commitmentSet (ςs n)).Nonempty := by
    filter_upwards [ev1, ev2, ev3, ev4] with n h1 h2 h3 h4
    have hn0 := hςs n
    have hn1 : ςs n < ς1 := lt_of_lt_of_le h4 (min_le_right _ _)
    have hnς0 : ςs n < ς0 := lt_of_lt_of_le h4 (min_le_left _ _)
    apply Hne (ςs n) ⟨hn0, hnς0⟩
    intro c hc
    have hcpos : 0 < c := lt_of_lt_of_le hr hc.1
    have hlv := hlev _ h2
    have hcr : r / (1 + r) ≤ c / (1 + c) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [hc.1]
    have hcm : 1 / (1 + cmax) ≤ 1 / (1 + c) := by
      apply one_div_le_one_div_of_le (by linarith) (by linarith [hc.2])
    have ht0r : t0 ≤ r / (1 + r) := min_le_left _ _
    have ht0c : t0 ≤ 1 / (1 + cmax) := min_le_right _ _
    have hc1 : c / (1 + c) = 1 - 1 / (1 + c) := by field_simp; ring
    refine comb_crossing hcmax (kink κ1 B) hK hA hς hsep hθ hhd hhpos hhb hhi hl_eq hlL hlb
      (ha := ha) hn0 (hA3 _ ⟨hn0, hn1⟩) n (hsumn n) hE0pos hcpos h3 ?_ ?_ ?_
    · unfold OmN LamN at h1
      exact h1
    · unfold OmN at hlv
      linarith
    · unfold OmN at hlv
      rw [hc1]
      linarith
  -- extract the sequence
  obtain ⟨N, hN⟩ := eventually_atTop.1 key
  choose cn hcn using fun k : ℕ => hN (k + N) (by omega)
  refine ⟨fun k => ςs (k + N), cn, ?_, hcn, ?_⟩
  · have ht : Tendsto (fun k => ςs (k + N)) atTop (𝓝 0) :=
      hlim0.comp (tendsto_add_atTop_nat N)
    exact tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun k => hςs (k + N)⟩
  · rw [Metric.tendsto_atTop]
    intro ε' hε'
    obtain ⟨ς2, hς2, H2⟩ := hconc ε' hε'
    have ht : Tendsto (fun k => ςs (k + N)) atTop (𝓝 0) :=
      hlim0.comp (tendsto_add_atTop_nat N)
    obtain ⟨N', hN'⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hς2))
    refine ⟨N', fun k hk => ?_⟩
    rw [Real.dist_eq]
    exact H2 _ ⟨hςs _, hN' k hk⟩ _ (hcn k)

end

end ReputationExit.QA


/-! # FA2: an explicit super-fast sequence of comb scales

`sc 0 = s0`, `sc (k+1) = c_k · sc_k²` with `c_k` an explicit minimum of the constraints needed by
the crossing failure at every scale and by single crossing between scales. -/

namespace ReputationExit.QA

open ReputationExit.CN ReputationExit.CW MeasureTheory Set Filter Topology Real

noncomputable section

/-- The rate constant `c_k`. -/
def cc (A K Hb δ S Lh Sh s0 : ℝ) (k : ℕ) : ℝ :=
  min (1 / (2 * k + 5)) (min (δ * exp (-(2 * k + 5)) / (2 * Hb * A * s0))
    (min (δ * exp (-(2 * k + 5)) / (512 * Hb)) (min (δ * exp (-(2 * k + 3)) / (Hb * A))
    (min (1 / (256 * (S + 1))) (min (Bk A K k / (2 * Bk A K (k + 1)))
      (1 / ((k + 2) ^ 2 * (4 * Bk A K (k + 1)) *
        (Lh + Sh + 2 * (k + 1) * A * CL (Mf K (k + 1)) + 4 * (k + 1) ^ 2 * Bk A K (k + 1) ^ 2 +
          2 * (k + 1) * Bk A K (k + 1) + 1))))))))

/-- The scales. -/
def scs (A K Hb δ S Lh Sh s0 : ℝ) : ℕ → ℝ
  | 0 => s0
  | k + 1 => cc A K Hb δ S Lh Sh s0 k * scs A K Hb δ S Lh Sh s0 k ^ 2

section
variable {A K Hb δ S Lh Sh s0 : ℝ} (hA : 0 < A) (hK : 0 ≤ K) (hHb : 0 < Hb) (hδ : 0 < δ)
  (hS : 0 ≤ S) (hLh : 0 ≤ Lh) (hSh : 0 ≤ Sh) (hs0 : 0 < s0) (hs01 : s0 ≤ 1)

lemma Bk_pos (hA : 0 < A) (hK : 0 ≤ K) (k : ℕ) : 0 < Bk A K k := by
  unfold Bk; positivity

lemma Bk_mono (hA : 0 < A) (hK : 0 ≤ K) {j k : ℕ} (hjk : j ≤ k) : Bk A K j ≤ Bk A K k := by
  unfold Bk
  have : exp (2 * ((j + 1 : ℕ) : ℝ)) ≤ exp (2 * ((k + 1 : ℕ) : ℝ)) := by
    apply exp_le_exp.2; push_cast; have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    linarith
  have h1 : K * exp (2 * ((j + 1 : ℕ) : ℝ)) ≤ K * exp (2 * ((k + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left this hK
  have h2 : 4 * π * (K * exp (2 * ((j + 1 : ℕ) : ℝ))) ≤ 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ))) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith) hA.le

lemma CL_mono (hK : 0 ≤ K) {j k : ℕ} (hjk : j ≤ k) : CL (Mf K j) ≤ CL (Mf K k) := by
  unfold CL Mf
  have h0 : 0 ≤ K * exp (2 * (j : ℝ)) := by positivity
  have : K * exp (2 * (j : ℝ)) ≤ K * exp (2 * (k : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hK
    apply exp_le_exp.2; have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    linarith
  rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans this)]
  have h2 : (K * exp (2 * (j : ℝ))) ^ 2 ≤ (K * exp (2 * (k : ℝ))) ^ 2 := pow_le_pow_left₀ h0 this 2
  have hp := pi_pos
  have h3 : 128 * π * (K * exp (2 * (j : ℝ))) ≤ 128 * π * (K * exp (2 * (k : ℝ))) :=
    mul_le_mul_of_nonneg_left this (by positivity)
  have h4 : 16 * π ^ 2 * (K * exp (2 * (j : ℝ))) ^ 2 ≤ 16 * π ^ 2 * (K * exp (2 * (k : ℝ))) ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

include hA hK hHb hδ hS hLh hSh hs0 in
lemma cc_pos (k : ℕ) : 0 < cc A K Hb δ S Lh Sh s0 k := by
  have hB := Bk_pos hA hK k
  have hB1 := Bk_pos hA hK (k + 1)
  have hCL : 0 ≤ CL (Mf K (k + 1)) := by unfold CL; positivity
  unfold cc
  refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))

lemma cc_le1 (k : ℕ) : cc A K Hb δ S Lh Sh s0 k ≤ 1 / (2 * k + 5) := min_le_left _ _

lemma cc_le2 (k : ℕ) : cc A K Hb δ S Lh Sh s0 k ≤ δ * exp (-(2 * k + 5)) / (2 * Hb * A * s0) :=
  (min_le_right _ _).trans (min_le_left _ _)

lemma cc_le3 (k : ℕ) : cc A K Hb δ S Lh Sh s0 k ≤ δ * exp (-(2 * k + 5)) / (512 * Hb) :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

lemma cc_le4 (k : ℕ) : cc A K Hb δ S Lh Sh s0 k ≤ δ * exp (-(2 * k + 3)) / (Hb * A) :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))

lemma cc_le5 (k : ℕ) : cc A K Hb δ S Lh Sh s0 k ≤ 1 / (256 * (S + 1)) :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))

lemma cc_le6 (k : ℕ) : cc A K Hb δ S Lh Sh s0 k ≤ Bk A K k / (2 * Bk A K (k + 1)) :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))

lemma cc_le7 (k : ℕ) : cc A K Hb δ S Lh Sh s0 k ≤
    1 / ((k + 2) ^ 2 * (4 * Bk A K (k + 1)) *
        (Lh + Sh + 2 * (k + 1) * A * CL (Mf K (k + 1)) + 4 * (k + 1) ^ 2 * Bk A K (k + 1) ^ 2 +
          2 * (k + 1) * Bk A K (k + 1) + 1)) :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))

include hA hK hHb hδ hS hLh hSh hs0 hs01 in
lemma scs_pos_le (k : ℕ) : 0 < scs A K Hb δ S Lh Sh s0 k ∧ scs A K Hb δ S Lh Sh s0 k ≤ s0 := by
  induction k with
  | zero => exact ⟨hs0, le_rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hc := cc_pos hA hK hHb hδ hS hLh hSh hs0 k (Lh := Lh)
    have hc1 : cc A K Hb δ S Lh Sh s0 k ≤ 1 := by
      refine (cc_le1 k).trans ?_
      rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
    show 0 < cc A K Hb δ S Lh Sh s0 k * scs A K Hb δ S Lh Sh s0 k ^ 2 ∧
      cc A K Hb δ S Lh Sh s0 k * scs A K Hb δ S Lh Sh s0 k ^ 2 ≤ s0
    refine ⟨by positivity, ?_⟩
    have hsq : scs A K Hb δ S Lh Sh s0 k ^ 2 ≤ scs A K Hb δ S Lh Sh s0 k := by
      have : scs A K Hb δ S Lh Sh s0 k ≤ 1 := h2.trans hs01
      nlinarith
    calc cc A K Hb δ S Lh Sh s0 k * scs A K Hb δ S Lh Sh s0 k ^ 2
        ≤ 1 * scs A K Hb δ S Lh Sh s0 k := mul_le_mul hc1 hsq (by positivity) zero_le_one
      _ ≤ s0 := by linarith

include hA hK hHb hδ hS hLh hSh hs0 hs01 in
lemma scs_succ_le (k : ℕ) : scs A K Hb δ S Lh Sh s0 (k + 1) ≤
    cc A K Hb δ S Lh Sh s0 k * scs A K Hb δ S Lh Sh s0 k := by
  obtain ⟨h1, h2⟩ := scs_pos_le hA hK hHb hδ hS hLh hSh hs0 hs01 k
  have hc := cc_pos hA hK hHb hδ hS hLh hSh hs0 k (Lh := Lh)
  show cc A K Hb δ S Lh Sh s0 k * scs A K Hb δ S Lh Sh s0 k ^ 2 ≤ _
  have : scs A K Hb δ S Lh Sh s0 k ≤ 1 := h2.trans hs01
  have : scs A K Hb δ S Lh Sh s0 k ^ 2 ≤ scs A K Hb δ S Lh Sh s0 k := by nlinarith
  exact mul_le_mul_of_nonneg_left this hc.le

include hA hK hHb hδ hS hLh hSh hs0 hs01 in
lemma scs_sep (k : ℕ) : scs A K Hb δ S Lh Sh s0 (k + 1) * (2 * k + 5) ≤ scs A K Hb δ S Lh Sh s0 k := by
  have h := scs_succ_le hA hK hHb hδ hS hLh hSh hs0 hs01 k
  have h1 := (scs_pos_le hA hK hHb hδ hS hLh hSh hs0 hs01 k).1
  have hc := cc_le1 (A := A) (K := K) (Hb := Hb) (δ := δ) (S := S) (Lh := Lh) (Sh := Sh) (s0 := s0) k
  have h5 : (0 : ℝ) < 2 * k + 5 := by positivity
  have : cc A K Hb δ S Lh Sh s0 k * (2 * k + 5) ≤ 1 := by
    rw [le_div_iff₀ h5] at hc; linarith
  nlinarith

include hA hK hHb hδ hS hLh hSh hs0 hs01 in
lemma scs_ratio (k : ℕ) : Bk A K (k + 1) * scs A K Hb δ S Lh Sh s0 (k + 1) ≤
    Bk A K k * scs A K Hb δ S Lh Sh s0 k / 2 := by
  have h := scs_succ_le hA hK hHb hδ hS hLh hSh hs0 hs01 k
  have h1 := (scs_pos_le hA hK hHb hδ hS hLh hSh hs0 hs01 k).1
  have hc := cc_le6 (A := A) (K := K) (Hb := Hb) (δ := δ) (S := S) (Lh := Lh) (Sh := Sh) (s0 := s0) k
  have hB1 := Bk_pos hA hK (k + 1)
  have : Bk A K (k + 1) * cc A K Hb δ S Lh Sh s0 k ≤ Bk A K k / 2 := by
    rw [le_div_iff₀ (by positivity)] at hc
    nlinarith
  calc Bk A K (k + 1) * scs A K Hb δ S Lh Sh s0 (k + 1)
      ≤ Bk A K (k + 1) * (cc A K Hb δ S Lh Sh s0 k * scs A K Hb δ S Lh Sh s0 k) :=
        mul_le_mul_of_nonneg_left h hB1.le
    _ = (Bk A K (k + 1) * cc A K Hb δ S Lh Sh s0 k) * scs A K Hb δ S Lh Sh s0 k := by ring
    _ ≤ Bk A K k / 2 * scs A K Hb δ S Lh Sh s0 k := mul_le_mul_of_nonneg_right this h1.le
    _ = Bk A K k * scs A K Hb δ S Lh Sh s0 k / 2 := by ring

include hA hK hHb hδ hS hLh hSh hs0 hs01 in
lemma scs_geom (n k : ℕ) : Bk A K (k + n) * scs A K Hb δ S Lh Sh s0 (k + n) ≤
    (1 / 2) ^ k * (Bk A K n * scs A K Hb δ S Lh Sh s0 n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := scs_ratio hA hK hHb hδ hS hLh hSh hs0 hs01 (k + n)
    rw [show k + 1 + n = k + n + 1 by omega, pow_succ]
    calc Bk A K (k + n + 1) * scs A K Hb δ S Lh Sh s0 (k + n + 1)
        ≤ Bk A K (k + n) * scs A K Hb δ S Lh Sh s0 (k + n) / 2 := h
      _ ≤ (1 / 2) ^ k * (Bk A K n * scs A K Hb δ S Lh Sh s0 n) / 2 := by linarith
      _ = (1 / 2) ^ k * (1 / 2) * (Bk A K n * scs A K Hb δ S Lh Sh s0 n) := by ring

include hA hK hHb hδ hS hLh hSh hs0 hs01 in
lemma scs_summable (n : ℕ) : Summable (fun k : ℕ =>
    A * (16 + 4 * π * (K * exp (2 * ((k + n + 1 : ℕ) : ℝ)))) * scs A K Hb δ S Lh Sh s0 (k + n)) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => scs_geom hA hK hHb hδ hS hLh hSh hs0 hs01 n k)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
  exact (mul_pos (Bk_pos hA hK (k + n)) (scs_pos_le hA hK hHb hδ hS hLh hSh hs0 hs01 (k + n)).1).le

include hA hK hHb hδ hS hLh hSh hs0 hs01 in
lemma scs_tsum_le (n : ℕ) : ∑' k : ℕ,
    A * (16 + 4 * π * (K * exp (2 * ((k + n + 1 : ℕ) : ℝ)))) * scs A K Hb δ S Lh Sh s0 (k + n) ≤
    2 * (Bk A K n * scs A K Hb δ S Lh Sh s0 n) := by
  have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_right
    (Bk A K n * scs A K Hb δ S Lh Sh s0 n)
  calc _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k * (Bk A K n * scs A K Hb δ S Lh Sh s0 n) :=
        Summable.tsum_le_tsum (fun k => scs_geom hA hK hHb hδ hS hLh hSh hs0 hs01 n k)
          (scs_summable hA hK hHb hδ hS hLh hSh hs0 hs01 n) hg
    _ = 2 * (Bk A K n * scs A K Hb δ S Lh Sh s0 n) := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

include hA hK hHb hδ hS hLh hSh hs0 hs01 in
lemma OmN_le (n : ℕ) : OmN A K (scs A K Hb δ S Lh Sh s0) n ≤
    4 * (Bk A K n * scs A K Hb δ S Lh Sh s0 n) := by
  unfold OmN
  have := scs_tsum_le hA hK hHb hδ hS hLh hSh hs0 hs01 n
  linarith

include hA hK hHb hδ hS hLh hSh hs0 hs01 in
lemma OmN_pos (n : ℕ) : 0 < OmN A K (scs A K Hb δ S Lh Sh s0) n := by
  unfold OmN
  have hs := scs_summable hA hK hHb hδ hS hLh hSh hs0 hs01 n
  have hpos : ∀ k, 0 < A * (16 + 4 * π * (K * exp (2 * ((k + n + 1 : ℕ) : ℝ)))) *
      scs A K Hb δ S Lh Sh s0 (k + n) := fun k =>
    mul_pos (Bk_pos hA hK (k + n)) (scs_pos_le hA hK hHb hδ hS hLh hSh hs0 hs01 (k + n)).1
  have := hs.tsum_pos (fun k => (hpos k).le) 0 (hpos 0)
  linarith

/-- The noise levels between scales. -/
def sqs (A K Hb δ S Lh Sh s0 : ℝ) (n : ℕ) : ℝ := (n + 1) * OmN A K (scs A K Hb δ S Lh Sh s0) n

/-- The key smallness of `4 B_{n+1} sc_{n+1}` against the Lipschitz constants. -/
lemma key_small (n : ℕ) (X : ℝ)
    (hXle : X ≤ Lh + Sh + 2 * (n + 1) * A * CL (Mf K (n + 1)) + 4 * (n + 1) ^ 2 * Bk A K (n + 1) ^ 2 +
          2 * (n + 1) * Bk A K (n + 1) + 1)
    (hA : 0 < A) (hK : 0 ≤ K) (hLh : 0 ≤ Lh) (hSh : 0 ≤ Sh) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : c ≤ 1 / ((n + 2) ^ 2 * (4 * Bk A K (n + 1)) *
        (Lh + Sh + 2 * (n + 1) * A * CL (Mf K (n + 1)) + 4 * (n + 1) ^ 2 * Bk A K (n + 1) ^ 2 +
          2 * (n + 1) * Bk A K (n + 1) + 1))) :
    ((n + 1 : ℕ) + 1 : ℝ) * (4 * Bk A K (n + 1) * c) * X ≤ 1 / ((n + 1 : ℕ) + 1) := by
  have hB := Bk_pos hA hK (n + 1)
  have hCL : 0 ≤ CL (Mf K (n + 1)) := by unfold CL; positivity
  set Y := Lh + Sh + 2 * (n + 1) * A * CL (Mf K (n + 1)) + 4 * (n + 1) ^ 2 * Bk A K (n + 1) ^ 2 +
          2 * (n + 1) * Bk A K (n + 1) + 1 with hY
  have hY0 : 0 < Y := by rw [hY]; positivity
  push_cast
  have hn : (0 : ℝ) < n + 2 := by positivity
  rw [le_div_iff₀ (by positivity)] at hc
  rw [le_div_iff₀ (by positivity)]
  have h1 : (n + 1 + 1 : ℝ) * (4 * Bk A K (n + 1) * c) * X * (n + 1 + 1) ≤
      c * ((n + 2) ^ 2 * (4 * Bk A K (n + 1)) * Y) := by
    have : (n + 1 + 1 : ℝ) * (4 * Bk A K (n + 1) * c) * X * (n + 1 + 1) =
        c * ((n + 2) ^ 2 * (4 * Bk A K (n + 1)) * X) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hc0
    exact mul_le_mul_of_nonneg_left hXle (by positivity)
  linarith

end

end

end ReputationExit.QA


/-! # FA3: the explicit scales satisfy the crossing-failure and the between-scale conditions -/

namespace ReputationExit.QA

open ReputationExit.CN ReputationExit.CW MeasureTheory Set Filter Topology Real

noncomputable section

lemma exp_neg_le_two_div_sq {y : ℝ} (hy : 0 < y) : exp (-y) ≤ 2 / y ^ 2 := by
  have h := quadratic_le_exp_of_nonneg hy.le
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity)]
  have : y ^ 2 / 2 ≤ exp y := by nlinarith
  calc (2 / y ^ 2)⁻¹ = y ^ 2 / 2 := by rw [inv_div]
    _ ≤ exp y := this

lemma tendsto_zero_of_succ_le {f : ℕ → ℝ} (h0 : ∀ n, 0 ≤ f n)
    (h : ∀ j : ℕ, f (j + 1) ≤ 1 / ((j + 1 : ℕ) + 1 : ℝ)) : Tendsto f atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hl : Tendsto (fun j : ℕ => 1 / (((j + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat 1)
  exact squeeze_zero (fun j => h0 (j + 1)) h hl

section
variable {A K Hb δ S Lh Sh s0 : ℝ} (hA : 0 < A) (hK : 0 ≤ K) (hHb : 0 < Hb) (hδ : 0 < δ)
  (hS : 0 ≤ S) (hLh : 0 ≤ Lh) (hSh : 0 ≤ Sh) (hs0 : 0 < s0) (hs01 : s0 ≤ 1)

include hA hK hHb hδ hS hLh hSh hs0 hs01 in
lemma scs_anti {j k : ℕ} (hjk : j ≤ k) :
    scs A K Hb δ S Lh Sh s0 k ≤ scs A K Hb δ S Lh Sh s0 j := by
  have : Antitone (scs A K Hb δ S Lh Sh s0) := by
    apply antitone_nat_of_succ_le
    intro n
    have h := scs_sep hA hK hHb hδ hS hLh hSh hs0 hs01 n
    have h1 := (scs_pos_le hA hK hHb hδ hS hLh hSh hs0 hs01 (n + 1)).1
    have : (1 : ℝ) ≤ 2 * n + 5 := by have := n.cast_nonneg (α := ℝ); linarith
    nlinarith
  exact this hjk

include hA hK hHb hδ hS hLh hSh hs0 hs01 in
lemma sqs_succ_le (j : ℕ) (X : ℝ)
    (hX : X ≤ Lh + Sh + 2 * (j + 1) * A * CL (Mf K (j + 1)) + 4 * (j + 1) ^ 2 * Bk A K (j + 1) ^ 2 +
          2 * (j + 1) * Bk A K (j + 1) + 1) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hQ : scs A K Hb δ S Lh Sh s0 (j + 1) * Q ≤ cc A K Hb δ S Lh Sh s0 j * X) :
    sqs A K Hb δ S Lh Sh s0 (j + 1) * Q ≤ 1 / ((j + 1 : ℕ) + 1 : ℝ) := by
  have hc0 := (cc_pos hA hK hHb hδ hS hLh hSh hs0 j (Lh := Lh)).le
  have hk := key_small j X hX hA hK hLh hSh _ hc0 (cc_le7 j)
  have hom := OmN_le hA hK hHb hδ hS hLh hSh hs0 hs01 (j + 1)
  have hB := Bk_pos hA hK (j + 1)
  unfold sqs
  calc ((j + 1 : ℕ) + 1 : ℝ) * OmN A K (scs A K Hb δ S Lh Sh s0) (j + 1) * Q
      ≤ ((j + 1 : ℕ) + 1 : ℝ) * (4 * (Bk A K (j + 1) * scs A K Hb δ S Lh Sh s0 (j + 1))) * Q := by
        apply mul_le_mul_of_nonneg_right _ hQ0
        exact mul_le_mul_of_nonneg_left hom (by positivity)
    _ = ((j + 1 : ℕ) + 1 : ℝ) * (4 * Bk A K (j + 1)) * (scs A K Hb δ S Lh Sh s0 (j + 1) * Q) := by
        ring
    _ ≤ ((j + 1 : ℕ) + 1 : ℝ) * (4 * Bk A K (j + 1)) * (cc A K Hb δ S Lh Sh s0 j * X) :=
        mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = ((j + 1 : ℕ) + 1 : ℝ) * (4 * Bk A K (j + 1) * cc A K Hb δ S Lh Sh s0 j) * X := by ring
    _ ≤ 1 / ((j + 1 : ℕ) + 1 : ℝ) := hk

include hA hK hHb hδ hS hLh hSh hs0 hs01 in
lemma sum_B_le (j : ℕ) : ∑ k ∈ Finset.range (j + 1), 2 * Bk A K k ≤ 2 * (j + 1) * Bk A K (j + 1) := by
  calc ∑ k ∈ Finset.range (j + 1), 2 * Bk A K k ≤ ∑ k ∈ Finset.range (j + 1), 2 * Bk A K (j + 1) := by
        apply Finset.sum_le_sum; intro k hk
        have := Bk_mono hA hK (show k ≤ j + 1 by simp at hk; omega)
        linarith
    _ = 2 * (j + 1) * Bk A K (j + 1) := by simp; ring

include hA hK hHb hδ hS hLh hSh hs0 hs01 in
lemma sum_CL_le (j : ℕ) : ∑ k ∈ Finset.range (j + 1), 2 * (A * (CL (Mf K (k + 1)) / scs A K Hb δ S Lh Sh s0 k)) ≤
    2 * (j + 1) * A * CL (Mf K (j + 1)) / scs A K Hb δ S Lh Sh s0 j := by
  have hsj := (scs_pos_le hA hK hHb hδ hS hLh hSh hs0 hs01 j).1
  calc ∑ k ∈ Finset.range (j + 1), 2 * (A * (CL (Mf K (k + 1)) / scs A K Hb δ S Lh Sh s0 k))
      ≤ ∑ k ∈ Finset.range (j + 1), 2 * (A * (CL (Mf K (j + 1)) / scs A K Hb δ S Lh Sh s0 j)) := by
        apply Finset.sum_le_sum; intro k hk
        have hkj : k ≤ j := by simp at hk; omega
        have h1 := CL_mono hK (show k + 1 ≤ j + 1 by omega)
        have h2 := scs_anti hA hK hHb hδ hS hLh hSh hs0 hs01 hkj
        have hsk := (scs_pos_le hA hK hHb hδ hS hLh hSh hs0 hs01 k).1
        have hCL : 0 ≤ CL (Mf K (k + 1)) := by unfold CL; positivity
        have : CL (Mf K (k + 1)) / scs A K Hb δ S Lh Sh s0 k ≤
            CL (Mf K (j + 1)) / scs A K Hb δ S Lh Sh s0 j := by
          calc CL (Mf K (k + 1)) / scs A K Hb δ S Lh Sh s0 k
              ≤ CL (Mf K (k + 1)) / scs A K Hb δ S Lh Sh s0 j :=
                div_le_div_of_nonneg_left hCL hsj h2
            _ ≤ CL (Mf K (j + 1)) / scs A K Hb δ S Lh Sh s0 j :=
                div_le_div_of_nonneg_right h1 hsj.le
        have := mul_le_mul_of_nonneg_left this hA.le
        linarith
    _ = 2 * (j + 1) * A * CL (Mf K (j + 1)) / scs A K Hb δ S Lh Sh s0 j := by
        simp; field_simp

include hA hK hHb hδ hS hLh hSh hs0 hs01 in
theorem scs_limits :
    (∀ n, 0 < sqs A K Hb δ S Lh Sh s0 n) ∧
    Tendsto (sqs A K Hb δ S Lh Sh s0) atTop (𝓝 0) ∧
    Tendsto (fun n => OmN A K (scs A K Hb δ S Lh Sh s0) n) atTop (𝓝 0) ∧
    Tendsto (fun n => OmN A K (scs A K Hb δ S Lh Sh s0) n / sqs A K Hb δ S Lh Sh s0 n) atTop (𝓝 0) ∧
    Tendsto (fun n => LamN Lh A K (scs A K Hb δ S Lh Sh s0) n * sqs A K Hb δ S Lh Sh s0 n) atTop (𝓝 0) ∧
    Tendsto (fun n => TN Sh A K n * sqs A K Hb δ S Lh Sh s0 n) atTop (𝓝 0) := by
  have hOm := OmN_pos hA hK hHb hδ hS hLh hSh hs0 hs01
  have hpos : ∀ n, 0 < sqs A K Hb δ S Lh Sh s0 n := fun n => by unfold sqs; have := hOm n; positivity
  have hB := fun k => Bk_pos hA hK k
  have hY : ∀ j : ℕ, 0 ≤ Lh + Sh + 2 * (j + 1) * A * CL (Mf K (j + 1)) +
      4 * (j + 1) ^ 2 * Bk A K (j + 1) ^ 2 + 2 * (j + 1) * Bk A K (j + 1) := by
    intro j
    have hCL : 0 ≤ CL (Mf K (j + 1)) := by unfold CL; positivity
    have := hB (j + 1)
    positivity
  have hsc := fun k => scs_pos_le hA hK hHb hδ hS hLh hSh hs0 hs01 k
  have hc := fun k => (cc_pos hA hK hHb hδ hS hLh hSh hs0 k (Lh := Lh))
  have hscc : ∀ j, scs A K Hb δ S Lh Sh s0 (j + 1) ≤ cc A K Hb δ S Lh Sh s0 j := by
    intro j
    have h := scs_succ_le hA hK hHb hδ hS hLh hSh hs0 hs01 j
    have : scs A K Hb δ S Lh Sh s0 j ≤ 1 := (hsc j).2.trans hs01
    have := hc j
    nlinarith
  -- sqs → 0
  have hsq : Tendsto (sqs A K Hb δ S Lh Sh s0) atTop (𝓝 0) := by
    apply tendsto_zero_of_succ_le (fun n => (hpos n).le)
    intro j
    have := sqs_succ_le hA hK hHb hδ hS hLh hSh hs0 hs01 j 1 (by linarith [hY j]) 1 zero_le_one
      (by rw [mul_one, mul_one]; exact hscc j)
    simpa using this
  refine ⟨hpos, hsq, ?_, ?_, ?_, ?_⟩
  · -- OmN ≤ sqs
    refine squeeze_zero (fun n => (hOm n).le) (fun n => ?_) hsq
    unfold sqs
    have := hOm n
    have : (1 : ℝ) ≤ n + 1 := by have := n.cast_nonneg (α := ℝ); linarith
    nlinarith
  · have : (fun n => OmN A K (scs A K Hb δ S Lh Sh s0) n / sqs A K Hb δ S Lh Sh s0 n) =
        fun n : ℕ => 1 / ((n : ℝ) + 1) := by
      funext n; unfold sqs; have := hOm n; field_simp
    rw [this]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  · apply tendsto_zero_of_succ_le
    · intro n
      have hCLn : ∀ k, 0 ≤ CL (Mf K (k + 1)) := fun k => by unfold CL; positivity
      have : 0 ≤ LamN Lh A K (scs A K Hb δ S Lh Sh s0) n := by
        unfold LamN
        have : 0 ≤ ∑ k ∈ Finset.range n, 2 * (A * (CL (Mf K (k + 1)) / scs A K Hb δ S Lh Sh s0 k)) :=
          Finset.sum_nonneg fun k _ => by have := (hsc k).1; have := hCLn k; positivity
        nlinarith [sq_nonneg (∑ k ∈ Finset.range n, 2 * Bk A K k)]
      exact mul_nonneg this (hpos n).le
    intro j
    rw [mul_comm]
    have hCL : 0 ≤ CL (Mf K (j + 1)) := by unfold CL; positivity
    have hsj := hsc j
    set s := scs A K Hb δ S Lh Sh s0 j with hs
    have hL : LamN Lh A K (scs A K Hb δ S Lh Sh s0) (j + 1) ≤
        Lh + 2 * (j + 1) * A * CL (Mf K (j + 1)) / s + (2 * (j + 1) * Bk A K (j + 1)) ^ 2 := by
      unfold LamN
      have h1 := sum_CL_le hA hK hHb hδ hS hLh hSh hs0 hs01 j
      have h2 := sum_B_le hA hK hHb hδ hS hLh hSh hs0 hs01 j
      have h3 : 0 ≤ ∑ k ∈ Finset.range (j + 1), 2 * Bk A K k :=
        Finset.sum_nonneg fun k _ => by have := hB k; positivity
      have h4 := mul_le_mul h2 h2 h3 (by have := hB (j + 1); positivity)
      rw [← hs] at h1
      nlinarith
    have hLnn : 0 ≤ LamN Lh A K (scs A K Hb δ S Lh Sh s0) (j + 1) := by
      unfold LamN
      have : 0 ≤ ∑ k ∈ Finset.range (j + 1), 2 * (A * (CL (Mf K (k + 1)) / scs A K Hb δ S Lh Sh s0 k)) :=
        Finset.sum_nonneg fun k _ => by
          have := (hsc k).1; have : 0 ≤ CL (Mf K (k + 1)) := by unfold CL; positivity
          positivity
      nlinarith [sq_nonneg (∑ k ∈ Finset.range (j + 1), 2 * Bk A K k)]
    apply sqs_succ_le hA hK hHb hδ hS hLh hSh hs0 hs01 j
      (Lh + 2 * (j + 1) * A * CL (Mf K (j + 1)) + 4 * (j + 1) ^ 2 * Bk A K (j + 1) ^ 2)
      (by have := hB (j + 1); nlinarith) _ hLnn
    -- sc(j+1) * Lam ≤ cc * X
    have hs1 : s ≤ 1 := hsj.2.trans hs01
    have hs0' : 0 < s := hsj.1
    show cc A K Hb δ S Lh Sh s0 j * s ^ 2 * LamN Lh A K (scs A K Hb δ S Lh Sh s0) (j + 1) ≤ _
    have hcj := (hc j).le
    calc cc A K Hb δ S Lh Sh s0 j * s ^ 2 * LamN Lh A K (scs A K Hb δ S Lh Sh s0) (j + 1)
        ≤ cc A K Hb δ S Lh Sh s0 j * s ^ 2 *
          (Lh + 2 * (j + 1) * A * CL (Mf K (j + 1)) / s + (2 * (j + 1) * Bk A K (j + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ = cc A K Hb δ S Lh Sh s0 j * (Lh * s ^ 2 + 2 * (j + 1) * A * CL (Mf K (j + 1)) * s +
            4 * (j + 1) ^ 2 * Bk A K (j + 1) ^ 2 * s ^ 2) := by field_simp; ring
      _ ≤ cc A K Hb δ S Lh Sh s0 j * (Lh + 2 * (j + 1) * A * CL (Mf K (j + 1)) +
            4 * (j + 1) ^ 2 * Bk A K (j + 1) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hcj
          have hs2 : s ^ 2 ≤ 1 := by nlinarith
          have e1 : Lh * s ^ 2 ≤ Lh := by nlinarith
          have e2 : 2 * (j + 1) * A * CL (Mf K (j + 1)) * s ≤ 2 * (j + 1) * A * CL (Mf K (j + 1)) := by
            have : 0 ≤ 2 * (j + 1) * A * CL (Mf K (j + 1)) := by positivity
            nlinarith
          have e3 : 4 * (j + 1) ^ 2 * Bk A K (j + 1) ^ 2 * s ^ 2 ≤ 4 * (j + 1) ^ 2 * Bk A K (j + 1) ^ 2 := by
            have : 0 ≤ 4 * (j + 1) ^ 2 * Bk A K (j + 1) ^ 2 := by positivity
            nlinarith
          linarith
  · apply tendsto_zero_of_succ_le
    · intro n
      have : 0 ≤ TN Sh A K n := by
        unfold TN
        have : 0 ≤ ∑ k ∈ Finset.range n, 2 * Bk A K k :=
          Finset.sum_nonneg fun k _ => by have := hB k; positivity
        linarith
      exact mul_nonneg this (hpos n).le
    intro j
    rw [mul_comm]
    have hT : TN Sh A K (j + 1) ≤ Sh + 2 * (j + 1) * Bk A K (j + 1) := by
      unfold TN; have := sum_B_le hA hK hHb hδ hS hLh hSh hs0 hs01 j; linarith
    have hTnn : 0 ≤ TN Sh A K (j + 1) := by
      unfold TN
      have : 0 ≤ ∑ k ∈ Finset.range (j + 1), 2 * Bk A K k :=
        Finset.sum_nonneg fun k _ => by have := hB k; positivity
      linarith
    apply sqs_succ_le hA hK hHb hδ hS hLh hSh hs0 hs01 j (Sh + 2 * (j + 1) * Bk A K (j + 1))
      (by have := hB (j + 1); have : 0 ≤ CL (Mf K (j + 1)) := (by unfold CL; positivity)
          have : 0 ≤ 2 * ((j : ℝ) + 1) * A * CL (Mf K (j + 1)) := by positivity
          have : 0 ≤ 4 * ((j : ℝ) + 1) ^ 2 * Bk A K (j + 1) ^ 2 := by positivity
          linarith) _ hTnn
    have := hscc j
    have hcj := (hc j).le
    have hsp := (hsc (j + 1)).1
    calc scs A K Hb δ S Lh Sh s0 (j + 1) * TN Sh A K (j + 1)
        ≤ cc A K Hb δ S Lh Sh s0 j * TN Sh A K (j + 1) := mul_le_mul_of_nonneg_right this hTnn
      _ ≤ cc A K Hb δ S Lh Sh s0 j * (Sh + 2 * (j + 1) * Bk A K (j + 1)) :=
          mul_le_mul_of_nonneg_left hT hcj

include hA hK hHb hδ hS hLh hSh hs0 hs01 in
/-- The crossing-failure conditions at every scale `m`. -/
theorem scs_cf (m : ℕ) :
    S * scs A K Hb δ S Lh Sh s0 (m + 1) ≤ 1 / 256 ∧
    Hb * exp (-(1 / 8 / (2 * scs A K Hb δ S Lh Sh s0 (m + 1)))) ≤
      δ * scs A K Hb δ S Lh Sh s0 (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)) ∧
    Hb * A * scs A K Hb δ S Lh Sh s0 (m + 2) ≤
      δ * scs A K Hb δ S Lh Sh s0 (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)) ∧
    Hb * (A * scs A K Hb δ S Lh Sh s0 0) * exp (-((scs A K Hb δ S Lh Sh s0 m * (2 * m + 2) -
        scs A K Hb δ S Lh Sh s0 (m + 1) / 16) / scs A K Hb δ S Lh Sh s0 (m + 1))) ≤
      δ * scs A K Hb δ S Lh Sh s0 (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)) := by
  have hsc := fun k => scs_pos_le hA hK hHb hδ hS hLh hSh hs0 hs01 k
  have hc := fun k => (cc_pos hA hK hHb hδ hS hLh hSh hs0 k (Lh := Lh))
  have hsucc := fun k => scs_succ_le hA hK hHb hδ hS hLh hSh hs0 hs01 k
  set σ := scs A K Hb δ S Lh Sh s0 (m + 1) with hσ
  set s := scs A K Hb δ S Lh Sh s0 m with hs
  have hσ0 : 0 < σ := (hsc (m + 1)).1
  have hs0' : 0 < s := (hsc m).1
  have hs1 : s ≤ 1 := (hsc m).2.trans hs01
  have hσc : σ ≤ cc A K Hb δ S Lh Sh s0 m * s := hsucc m
  have hσc' : σ ≤ cc A K Hb δ S Lh Sh s0 m := by
    have := hc m; nlinarith
  have hE : exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)) = exp (-(2 * (m : ℝ) + 5)) := by
    congr 1; push_cast; ring
  rw [hE]
  have hEp := exp_pos (-(2 * (m : ℝ) + 5))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h5 := cc_le5 (A := A) (K := K) (Hb := Hb) (δ := δ) (S := S) (Lh := Lh) (Sh := Sh) (s0 := s0) m
    have : σ ≤ 1 / (256 * (S + 1)) := hσc'.trans h5
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  · -- hT
    have h3 := cc_le3 (A := A) (K := K) (Hb := Hb) (δ := δ) (S := S) (Lh := Lh) (Sh := Sh) (s0 := s0) m
    have hσ3 : σ ≤ δ * exp (-(2 * (m : ℝ) + 5)) / (512 * Hb) := hσc'.trans h3
    rw [le_div_iff₀ (by positivity)] at hσ3
    have hy : 1 / 8 / (2 * σ) = 1 / (16 * σ) := by field_simp; ring
    rw [hy]
    have he := exp_neg_le_two_div_sq (show 0 < 1 / (16 * σ) by positivity)
    have : 2 / (1 / (16 * σ)) ^ 2 = 512 * σ ^ 2 := by field_simp; ring
    rw [this] at he
    calc Hb * exp (-(1 / (16 * σ))) ≤ Hb * (512 * σ ^ 2) := mul_le_mul_of_nonneg_left he hHb.le
      _ = σ * (σ * (512 * Hb)) := by ring
      _ ≤ σ * (δ * exp (-(2 * (m : ℝ) + 5))) := mul_le_mul_of_nonneg_left hσ3 hσ0.le
      _ = δ * σ * exp (-(2 * (m : ℝ) + 5)) := by ring
  · -- hN2
    have h4 := cc_le4 (A := A) (K := K) (Hb := Hb) (δ := δ) (S := S) (Lh := Lh) (Sh := Sh) (s0 := s0) (m + 1)
    have hE2 : exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)) = exp (-(2 * (m : ℝ) + 5)) := hE
    rw [hE2] at h4
    rw [le_div_iff₀ (by positivity)] at h4
    have hn := hsucc (m + 1)
    rw [← hσ] at hn
    have hc1 := (hc (m + 1)).le
    calc Hb * A * scs A K Hb δ S Lh Sh s0 (m + 2) ≤ Hb * A * (cc A K Hb δ S Lh Sh s0 (m + 1) * σ) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
      _ = σ * (cc A K Hb δ S Lh Sh s0 (m + 1) * (Hb * A)) := by ring
      _ ≤ σ * (δ * exp (-(2 * (m : ℝ) + 5))) := mul_le_mul_of_nonneg_left h4 hσ0.le
      _ = δ * σ * exp (-(2 * (m : ℝ) + 5)) := by ring
  · -- hP
    have h2 := cc_le2 (A := A) (K := K) (Hb := Hb) (δ := δ) (S := S) (Lh := Lh) (Sh := Sh) (s0 := s0) m
    have h1 := cc_le1 (A := A) (K := K) (Hb := Hb) (δ := δ) (S := S) (Lh := Lh) (Sh := Sh) (s0 := s0) m
    set c := cc A K Hb δ S Lh Sh s0 m with hcdef
    have hc0 := hc m
    rw [← hcdef] at hc0
    have hσdef : σ = c * s ^ 2 := rfl
    set ρ := c * s with hρ
    have hρ0 : 0 < ρ := by positivity
    have hc5 : c ≤ 1 / 5 := by
      refine h1.trans ?_
      apply one_div_le_one_div_of_le (by norm_num); have := m.cast_nonneg (α := ℝ); linarith
    have hρ5 : ρ ≤ 1 / 5 := by rw [hρ]; nlinarith
    have hσρ : σ = ρ * s := by rw [hσdef, hρ]; ring
    -- the exponent
    have hy : 1 / ρ ≤ (s * (2 * m + 2) - σ / 16) / σ := by
      rw [hσρ]
      have : (s * (2 * m + 2) - ρ * s / 16) / (ρ * s) = (2 * m + 2) / ρ - 1 / 16 := by
        field_simp
      rw [this]
      have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
      have h5ρ : 5 ≤ 1 / ρ := by rw [le_div_iff₀ hρ0]; linarith
      have : (2 * m + 2) / ρ = (2 * m + 2) * (1 / ρ) := by ring
      rw [this]; nlinarith
    have he1 : exp (-((s * (2 * m + 2) - σ / 16) / σ)) ≤ exp (-(1 / ρ)) := exp_le_exp.2 (by linarith)
    have he2 := exp_neg_le_two_div_sq (show 0 < 1 / ρ by positivity)
    have : 2 / (1 / ρ) ^ 2 = 2 * ρ ^ 2 := by field_simp
    rw [this] at he2
    rw [le_div_iff₀ (by positivity)] at h2
    have hs0e : scs A K Hb δ S Lh Sh s0 0 = s0 := rfl
    rw [hs0e]
    calc Hb * (A * s0) * exp (-((s * (2 * m + 2) - σ / 16) / σ)) ≤ Hb * (A * s0) * (2 * ρ ^ 2) :=
          mul_le_mul_of_nonneg_left (he1.trans he2) (by positivity)
      _ = ρ * s * (c * (2 * Hb * A * s0)) := by rw [hρ]; ring
      _ ≤ ρ * s * (δ * exp (-(2 * (m : ℝ) + 5))) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = δ * σ * exp (-(2 * (m : ℝ) + 5)) := by rw [hσρ]; ring

end

end

end ReputationExit.QA


/-! # FA8: the concrete counterexample family at a fixed variance `τ = 256 s²` -/

namespace ReputationExit.FA

open ReputationExit.CN ReputationExit.CW ReputationExit.QA ReputationExit.HM
open MeasureTheory Set Filter Topology Real

noncomputable section

/-- Frequency scale of the noise comb. -/
def KK : ℝ := 10 ^ 7

/-- The largest comb scale. -/
def s0c : ℝ := 1 / (49152 * Bk 1 KK 0)

/-- The a priori crossing margin. -/
def δc (s : ℝ) : ℝ := 1 / 2 * 1 * (lamlo s * exp (-(3 / 8 / 4000))) / 10 ^ 7

/-- The comb scales. -/
def scF (s : ℝ) : ℕ → ℝ := scs 1 KK 1 (δc s) (1 / s) (2 / s ^ 2) (1 / s) s0c

/-- The wiggle weight `1 + W̃`. -/
def wF (s : ℝ) (x : ℝ) : ℝ := 1 + Wt 1 KK (1 / 2) (3 / 4) (scF s) x

/-- The mixture weight. -/
def lamF (s : ℝ) : ℝ :=
  lam (256 * s ^ 2) (Zs (wF s) 4000) (Zs (wF s) s) (Vs (wF s) 4000) (Vs (wF s) s)

/-- The base density. -/
def hF (s : ℝ) : ℝ → ℝ := hm (lamF s) 4000 s

/-- The family of priors indexed by the variance. -/
def PF (τ : ℝ) : ℝ → ℝ := pr (hF (√τ / 16)) 1 KK (1 / 2) (3 / 4) (scF (√τ / 16))

/-- The game at scale `s`. -/
def Gs (s : ℝ) : RegimeGame :=
  ⟨51 / 50, by norm_num, kink (1 / 10 ^ 6) 100, 3 / 4, pr (hF s) 1 KK (1 / 2) (3 / 4) (scF s),
    qtail (1 / 2) KK⟩

lemma PF_eq {s : ℝ} (hs : 0 ≤ s) : PF (256 * s ^ 2) = pr (hF s) 1 KK (1 / 2) (3 / 4) (scF s) := by
  have : √(256 * s ^ 2) / 16 = s := by
    rw [show (256 : ℝ) * s ^ 2 = (16 * s) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring
  unfold PF; rw [this]

lemma KK_pos : (0 : ℝ) < KK := by unfold KK; norm_num

lemma B0_ge : 16 ≤ Bk 1 KK 0 := by
  unfold Bk
  have : 0 ≤ 4 * π * (KK * exp (2 * ((0 + 1 : ℕ) : ℝ))) := by have := KK_pos; positivity
  linarith

lemma s0c_pos : 0 < s0c := by unfold s0c; have := B0_ge; positivity

lemma s0c_le : s0c ≤ 1 / 16 := by
  unfold s0c; have := B0_ge
  apply one_div_le_one_div_of_le (by norm_num); nlinarith

section
variable {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 10 ^ 22)
include hs

lemma δc_pos : 0 < δc s := by unfold δc; have := lamlo_pos hs; positivity

lemma scF_pos_le (k : ℕ) : 0 < scF s k ∧ scF s k ≤ s0c :=
  scs_pos_le one_pos KK_pos.le one_pos (δc_pos hs) (by positivity) (by positivity) (by positivity)
    s0c_pos (s0c_le.trans (by norm_num)) k

lemma scF_sep (k : ℕ) : scF s (k + 1) * (2 * k + 5) ≤ scF s k :=
  scs_sep one_pos KK_pos.le one_pos (δc_pos hs) (by positivity) (by positivity) (by positivity)
    s0c_pos (s0c_le.trans (by norm_num)) k

lemma scF_pos (k : ℕ) : 0 < scF s k := (scF_pos_le hs k).1

lemma wF_cont : Continuous (wF s) :=
  continuous_const.add (Wt_cont (scF_pos hs) (scF_sep hs) zero_le_one)

lemma wF_ge (x : ℝ) : 1 ≤ wF s x := by
  unfold wF; linarith [Wt_nonneg (scF_pos hs) (scF_sep hs) zero_le_one (K := KK) (θs := 1 / 2)
    (mu := 3 / 4) x]

lemma wF_le (x : ℝ) : wF s x ≤ 2 := by
  unfold wF
  have h1 := Wt_le (scF_pos hs) (scF_sep hs) zero_le_one (K := KK) (θs := 1 / 2) (mu := 3 / 4) x
  have h2 : scF s 0 = s0c := rfl
  have := s0c_le
  rw [h2] at h1; linarith

include hs1

lemma lamF_props : 0 < 256 * s ^ 2 * Zs (wF s) s - Vs (wF s) s ∧
    0 < Vs (wF s) 4000 - 256 * s ^ 2 * Zs (wF s) 4000 ∧
    lamlo s ≤ lamF s ∧ lamF s ≤ s / (32 * 4000) := by
  have hwc := wF_cont hs
  have hw1 := wF_ge hs
  have hw2 := wF_le hs
  have h4 : (0 : ℝ) < 4000 := by norm_num
  have hVB0 : 0 ≤ Vs (wF s) s := le_trans (by positivity) (Vs_ge hwc hw1 hw2 hs)
  exact lam_bounds hs hs1 (Zs_ge hwc hw1 hw2 h4) (Zs_le hwc hw1 hw2 h4) (Zs_ge hwc hw1 hw2 hs)
    (Zs_le hwc hw1 hw2 hs) (Vs_ge hwc hw1 hw2 h4) (Vs_le hwc hw1 hw2 h4) hVB0 (Vs_le hwc hw1 hw2 hs)

lemma lamF_pos : 0 < lamF s := lt_of_lt_of_le (lamlo_pos hs) (lamF_props hs hs1).2.2.1

lemma lamF_lt : lamF s < 1 := by
  have := (lamF_props hs hs1).2.2.2
  have : s / (32 * 4000) < 1 := by
    rw [div_lt_one (by norm_num)]; linarith [show (1 : ℝ) / 10 ^ 22 < 32 * 4000 by norm_num]
  linarith

omit hs in
lemma s_le : s ≤ 4000 := hs1.trans (by norm_num)

/-! ## Facts about the base density -/

lemma hF_hasDerivAt (x : ℝ) : HasDerivAt (hF s) (hm' (lamF s) 4000 s x) x :=
  hm_hasDerivAt hs (s_le hs1) x

lemma hF_pos (x : ℝ) : 0 < hF s x := hm_pos (lamF_pos hs hs1) (lamF_lt hs hs1) x

lemma hF_le (x : ℝ) : hF s x ≤ 1 := hm_le_one (lamF_pos hs hs1) (lamF_lt hs hs1) x

lemma hF_int : Integrable (hF s) := hm_int hs (s_le hs1)

omit hs hs1 in
lemma hF_symm (x : ℝ) : hF s (3 / 4 + x) = hF s (3 / 4 - x) := hm_symm x

lemma hF_S (x : ℝ) : |hm' (lamF s) 4000 s x| ≤ 1 / s * hF s x :=
  hm'_le_hm (lamF_pos hs hs1) (lamF_lt hs hs1) hs (s_le hs1) x

/-! ## Summability of the scales -/

omit hs1 in
lemma scF_sum : Summable (fun k : ℕ => 1 * (16 + 4 * π * (KK * exp (2 * ((k + 1 : ℕ) : ℝ)))) * scF s k) := by
  have := scs_summable (S := 1 / s) (Lh := 2 / s ^ 2) (Sh := 1 / s) one_pos KK_pos.le one_pos
    (δc_pos hs) (by positivity) (by positivity) (by positivity) s0c_pos (s0c_le.trans (by norm_num)) 0
  exact this

omit hs1 in
lemma scF_G : 2 * ∑' k : ℕ, 1 * (16 + 4 * π * (KK * exp (2 * ((k + 1 : ℕ) : ℝ)))) * scF s k ≤
    1 / (768 * (1 + 2 * (1 / 2 : ℝ)) ^ 4) := by
  have := scs_tsum_le (S := 1 / s) (Lh := 2 / s ^ 2) (Sh := 1 / s) one_pos KK_pos.le one_pos
    (δc_pos hs) (by positivity) (by positivity) (by positivity) s0c_pos (s0c_le.trans (by norm_num)) 0
  simp only [add_zero] at this
  have e : scs 1 KK 1 (δc s) (1 / s) (2 / s ^ 2) (1 / s) s0c 0 = s0c := rfl
  rw [e] at this
  have hB := B0_ge
  have : 2 * (Bk 1 KK 0 * s0c) = 2 / 49152 := by unfold s0c; field_simp
  have h2 : ∑' k : ℕ, 1 * (16 + 4 * π * (KK * exp (2 * ((k + 1 : ℕ) : ℝ)))) * scF s k ≤ 2 / 49152 := by
    unfold scF; linarith
  have e2 : (1 : ℝ) / (768 * (1 + 2 * (1 / 2 : ℝ)) ^ 4) = 4 / 49152 := by norm_num
  rw [e2]; linarith

/-- Assumption 3 at every small noise level. -/
lemma Gs_A3 (ς : ℝ) (hς : ς ∈ Ioo 0 (s / 256)) : (Gs s).Assumption3 ς := by
  unfold Gs
  refine a3_wiggle (1 / 2) KK (by norm_num) KK_pos.le (51 / 50) (by norm_num) (kink (1 / 10 ^ 6) 100)
    (3 / 4) ⟨by norm_num, by norm_num⟩ (hF s) (hm' (lamF s) 4000 s) (1 / s) 1 (hF_hasDerivAt hs hs1)
    (hF_pos hs hs1) (hF_le hs hs1) (hF_int hs hs1) (hF_symm) (hF_S hs hs1) (by positivity) 1 (1 / 2)
    zero_le_one (scF s) (scF_pos hs) (scF_sep hs) (scF_sum hs) (scF_G hs) ς hς.1 ?_
  have := hς.2
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hs]
  norm_num; linarith

omit hs hs1 in
/-- The prior written with the weight `wF`. -/
lemma Gs_p (θ : ℝ) : (Gs s).p θ = hF s θ * wF s θ / ∫ t, hF s t * wF s t := rfl

lemma Gs_var_int : Integrable (fun θ => (θ - (Gs s).mu) ^ 2 * (Gs s).p θ) := by
  have := (hmqw_int (wF_cont hs) (wF_ge hs) (wF_le hs) hs (s_le hs1) (l := lamF s)).div_const
    (∫ t, hF s t * wF s t)
  refine this.congr (Eventually.of_forall fun θ => ?_)
  show (θ - 3 / 4) ^ 2 * (hm (lamF s) 4000 s θ * wF s θ) / (∫ t, hF s t * wF s t) =
    (θ - 3 / 4) ^ 2 * (hF s θ * wF s θ / ∫ t, hF s t * wF s t)
  unfold hF; ring

lemma Gs_variance : (Gs s).variance = 256 * s ^ 2 := by
  obtain ⟨hN, hD, -, -⟩ := lamF_props hs hs1
  have := variance_eq (wF_cont hs) (wF_ge hs) (wF_le hs) hs (s_le hs1) (l := lamF s) hN hD rfl
  exact this

/-! ## The normalizing constant -/

lemma Zw_eq : ∫ t, hF s t * wF s t = lamF s * Zs (wF s) 4000 + (1 - lamF s) * Zs (wF s) s :=
  hmw_integral (wF_cont hs) (wF_ge hs) (wF_le hs) hs (s_le hs1)

lemma Zw_ge1 : lamF s * (2 * 4000) ≤ ∫ t, hF s t * wF s t := by
  rw [Zw_eq hs hs1]
  have h1 := Zs_ge (wF_cont hs) (wF_ge hs) (wF_le hs) (show (0 : ℝ) < 4000 by norm_num)
  have h2 := Zs_ge (wF_cont hs) (wF_ge hs) (wF_le hs) hs
  have hl0 := lamF_pos hs hs1
  have hl1 := lamF_lt hs hs1
  have : 0 ≤ (1 - lamF s) * Zs (wF s) s := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma Zw_ge2 : s ≤ ∫ t, hF s t * wF s t := by
  rw [Zw_eq hs hs1]
  have h1 := Zs_ge (wF_cont hs) (wF_ge hs) (wF_le hs) (show (0 : ℝ) < 4000 by norm_num)
  have h2 := Zs_ge (wF_cont hs) (wF_ge hs) (wF_le hs) hs
  have hl0 := lamF_pos hs hs1
  have hl2 := (lamF_props hs hs1).2.2.2
  have hl12 : lamF s ≤ 1 / 2 := by
    refine hl2.trans ?_
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  nlinarith

lemma Zw_pos : 0 < ∫ t, hF s t * wF s t := lt_of_lt_of_le hs (Zw_ge2 hs hs1)

/-! ## `1 ∈ c*(0)` -/

theorem Gs_cstar : (1 : ℝ) ∈ (Gs s).cstarZero := by
  have hl0 := lamF_pos hs hs1
  have hl1 := lamF_lt hs hs1
  have hlo := (lamF_props hs hs1).2.2.1
  have hl2 := (lamF_props hs hs1).2.2.2
  have hZ1 := Zw_ge1 hs hs1
  have hZ2 := Zw_ge2 hs hs1
  have hZ := Zw_pos hs hs1
  set Z := ∫ t, hF s t * wF s t with hZdef
  have hwc := wF_cont hs
  have hw1 := wF_ge hs
  have hw2 := wF_le hs
  have hsAB := s_le hs1
  obtain ⟨hςs, hlim0, hlimΩ, hlimΩς, hlimΛ, hlimT⟩ := scs_limits (A := 1) (K := KK) (Hb := 1)
    (δ := δc s) (S := 1 / s) (Lh := 2 / s ^ 2) (Sh := 1 / s) (s0 := s0c) one_pos KK_pos.le one_pos
    (δc_pos hs) (by positivity) (by positivity) (by positivity) s0c_pos (s0c_le.trans (by norm_num))
  have hsumn := scs_summable (A := 1) (K := KK) (Hb := 1)
    (δ := δc s) (S := 1 / s) (Lh := 2 / s ^ 2) (Sh := 1 / s) (s0 := s0c) one_pos KK_pos.le one_pos
    (δc_pos hs) (by positivity) (by positivity) (by positivity) s0c_pos (s0c_le.trans (by norm_num))
  have hp : ∀ θ, pr (hF s) 1 KK (1 / 2) (3 / 4) (scF s) θ = hF s θ * wF s θ / Z := fun θ => rfl
  have key := one_mem_cstarZero (a := 1 / 2) (K := KK) (A := 1) (θs := 1 / 2) (mu := 3 / 4)
    (cmax := 51 / 50) (by norm_num) (by norm_num) (sc := scF s) (h := hF s)
    (h' := hm' (lamF s) 4000 s) (hl := hsc (lamF s) 4000 s) (Hb := 1) (Lh := 2 / s ^ 2) (Sh := 1 / s)
    (by norm_num) KK_pos.le zero_le_one (scF_pos hs) (scF_sep hs) (by norm_num)
    (hF_hasDerivAt hs hs1) (hF_pos hs hs1) (hF_le hs hs1) (hF_int hs hs1)
    (hsc_eq hl0 hl1) (hsc_lip hl0 hl1 hs hsAB) (hsc_bound hl0 hl1 hs hsAB)
    (κ1 := 1 / 10 ^ 6) (B := 100) (by norm_num) (by norm_num) (by norm_num)
    (s / 256) (by positivity) (fun ς hς => Gs_A3 hs hs1 ς hς) (Gs_var_int hs hs1)
    (m := lamF s * exp (-(1 / 4 / 4000)) / Z)
    (M := 2 * (lamF s + 2 * exp (-(1 / 4 / s))) / Z)
    (U := 2 * (lamF s * (4 * 4000) + 2 * s * exp (-(1 / 4 / s))) / Z)
    (L := lamF s * (4000 * exp (-(103 / 404 / 4000))) / Z)
    (hm_hκ hs hs1 hl0 hlo hZ1 hZ2) (by positivity)
    (fun θ hθ => by
      rw [hp]
      have h1 := hm_lo_mid hl0 hl1 hs hsAB θ hθ
      apply div_le_div_of_nonneg_right _ hZ.le
      have := hw1 θ
      have := hm_pos hl0 hl1 θ (sA := 4000) (sB := s)
      show lamF s * exp (-(1 / 4 / 4000)) ≤ hm (lamF s) 4000 s θ * wF s θ
      nlinarith)
    (by positivity)
    (fun θ hθ => by
      rw [hp]
      have h1 := hm_hi_low hl0 hl1 hs hsAB θ hθ.2
      apply div_le_div_of_nonneg_right _ hZ.le
      have := hw2 θ
      have := hm_pos hl0 hl1 θ (sA := 4000) (sB := s)
      show hm (lamF s) 4000 s θ * wF s θ ≤ 2 * (lamF s + 2 * exp (-(1 / 4 / s)))
      nlinarith)
    (by
      have h := hmw_tail_le hwc hw1 hw2 hs hsAB (l := lamF s) hl0 hl1 (d := 1 / 4) (by norm_num)
      have e : (3 / 4 - 1 / 4 : ℝ) = 1 / 2 := by norm_num
      rw [e] at h
      simp only [hp]
      rw [integral_div]
      exact div_le_div_of_nonneg_right h hZ.le)
    (hm_hU hs hs1 hl0 hlo hZ1 hZ2 hl2)
    (by positivity)
    (by
      have h := hmw_tail_ge hwc hw1 hw2 hs hsAB (l := lamF s) hl0 hl1 (d := 103 / 404) (by norm_num)
      have e : (3 / 4 - 103 / 404 : ℝ) = 1 / (1 + 51 / 50) := by norm_num
      rw [e] at h
      simp only [hp]
      rw [integral_div]
      exact div_le_div_of_nonneg_right h hZ.le)
    (by have := hm_hB hs hs1 hl0 hlo hZ1 hZ2; norm_num at this ⊢; linarith)
    _ hςs hsumn hlim0 hlimΩ hlimΩς hlimΛ hlimT
  exact key

/-! ## The crossing failure at every comb scale -/

theorem Gs_cross (m : ℕ) (hm : 600 ≤ m) :
    (Gs s).Assumption3 (scF s (m + 1)) ∧
    ∃ y1 y2 y3 : ℝ, y1 < y2 ∧ y2 < y3 ∧
      0 < (Gs s).gain (scF s (m + 1)) 1 (RegimeGame.cutoff y1).1 y1 ∧
      (Gs s).gain (scF s (m + 1)) 1 (RegimeGame.cutoff y2).1 y2 < 0 ∧
      0 < (Gs s).gain (scF s (m + 1)) 1 (RegimeGame.cutoff y3).1 y3 := by
  have hl0 := lamF_pos hs hs1
  have hl1 := lamF_lt hs hs1
  have hlo := (lamF_props hs hs1).2.2.1
  have hsAB := s_le hs1
  obtain ⟨hS, hT, hN2, hP⟩ := scs_cf (A := 1) (K := KK) (Hb := 1)
    (δ := δc s) (S := 1 / s) (Lh := 2 / s ^ 2) (Sh := 1 / s) (s0 := s0c) one_pos KK_pos.le one_pos
    (δc_pos hs) (by positivity) (by positivity) (by positivity) s0c_pos (s0c_le.trans (by norm_num)) m
  -- the margin with the true weight dominates the a priori one
  have hδ : δc s ≤ 1 / 2 * 1 * (lamF s * exp (-(3 / 8 / 4000))) / 10 ^ 7 := by
    unfold δc
    have := exp_pos (-(3 / 8 / 4000 : ℝ))
    have : lamlo s * exp (-(3 / 8 / 4000)) ≤ lamF s * exp (-(3 / 8 / 4000)) :=
      mul_le_mul_of_nonneg_right hlo this.le
    linarith
  have hmono : ∀ X : ℝ, X ≤ δc s * scF s (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)) →
      X ≤ 1 / 2 * 1 * (lamF s * exp (-(3 / 8 / 4000))) / 10 ^ 7 * scF s (m + 1) *
        exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)) := by
    intro X hX
    refine hX.trans ?_
    have := scF_pos hs (m + 1)
    have := exp_pos (-(2 * ((m + 1 : ℕ) : ℝ) + 3))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hδ (by positivity)
  have H := comb_gain_crossing_failure (1 / 2) KK (by norm_num) (by norm_num) (51 / 50) (by norm_num)
    (kink (1 / 10 ^ 6) 100) (3 / 4) ⟨by norm_num, by norm_num⟩ (by norm_num) (hF s)
    (hm' (lamF s) 4000 s) (1 / s) 1 (hF_hasDerivAt hs hs1) (hF_pos hs hs1) (hF_le hs hs1)
    (hF_int hs hs1) hF_symm (hF_S hs hs1) (by positivity) 1 one_pos le_rfl (scF s) (scF_pos hs)
    (scF_sep hs) ((scF_pos_le hs 0).2.trans s0c_le) (by have := (scF_pos_le hs 0).2; have := s0c_le; linarith)
    (scF_sum hs) (scF_G hs)
    (lamF s / 4000 + 2 * exp (-(1 / 8 / s)) / s) (lamF s * exp (-(3 / 8 / 4000)))
    (lamF s + 2 * exp (-(1 / 8 / s))) (by positivity) (by positivity)
    (hm_lip_loc hl0 hl1 hs hsAB) (hm_lo_loc hl0 hl1 hs hsAB) (hm_hi_loc hl0 hl1 hs hsAB)
    (by unfold KK; exact cf_hK hs hs1 hl0 hlo) (cf_hη hs hs1 hl0 hlo) m
    (by have e : (1 : ℝ) / (64 * (1 + 2 * (1 / 2)) ^ 2) = 1 / 256 := by norm_num
        rw [e]; exact hS) (cf_hm hs hs1 hl0 hlo hm) (hmono _ hT) (hmono _ hN2)
    (hmono _ hP)
  exact H

/-! ## Survival bound and vanishing scales -/

theorem Gs_tail : ∃ L > 0, ∫ θ in Ici (50 / 101 : ℝ), (Gs s).p θ ≤ 1 - L := by
  have hl0 := lamF_pos hs hs1
  have hl1 := lamF_lt hs hs1
  have hsAB := s_le hs1
  have hZ := Zw_pos hs hs1
  set Z := ∫ t, hF s t * wF s t with hZdef
  have hp : ∀ θ, (Gs s).p θ = hF s θ * wF s θ / Z := fun θ => rfl
  refine ⟨lamF s * (4000 * exp (-(103 / 404 / 4000))) / Z, by positivity, ?_⟩
  have hint : Integrable (Gs s).p :=
    pr_int (scF_pos hs) (scF_sep hs) zero_le_one (hF_hasDerivAt hs hs1) (hF_pos hs hs1)
      (hF_le hs hs1) (hF_int hs hs1)
  have hone : ∫ θ, (Gs s).p θ = 1 :=
    pr_one (scF_pos hs) (scF_sep hs) zero_le_one (hF_hasDerivAt hs hs1) (hF_pos hs hs1)
      (hF_le hs hs1) (hF_int hs hs1)
  have hsplit := integral_add_compl (measurableSet_Iio (a := (50 / 101 : ℝ))) hint
  rw [compl_Iio, hone] at hsplit
  have h := hmw_tail_ge (wF_cont hs) (wF_ge hs) (wF_le hs) hs hsAB (l := lamF s) hl0 hl1
    (d := 103 / 404) (by norm_num)
  have e : (3 / 4 - 103 / 404 : ℝ) = 50 / 101 := by norm_num
  rw [e] at h
  have hL : lamF s * (4000 * exp (-(103 / 404 / 4000))) / Z ≤ ∫ θ in Iio (50 / 101 : ℝ), (Gs s).p θ := by
    simp only [hp]
    rw [integral_div]
    exact div_le_div_of_nonneg_right h hZ.le
  linarith

omit hs1 in
theorem scF_tendsto : Tendsto (fun m : ℕ => scF s (m + 1)) atTop (𝓝 0) := by
  have hb : ∀ k : ℕ, scF s k ≤ s0c * (1 / 5) ^ k := by
    intro k
    induction k with
    | zero => simp; exact (scF_pos_le hs 0).2
    | succ k ih =>
      have h1 := scF_sep hs k
      have h2 := scF_pos hs (k + 1)
      have : scF s (k + 1) * 5 ≤ scF s k := by
        have : (5 : ℝ) ≤ 2 * k + 5 := by have := k.cast_nonneg (α := ℝ); linarith
        nlinarith
      rw [pow_succ]; nlinarith
  have hg : Tendsto (fun m : ℕ => s0c * (1 / 5 : ℝ) ^ (m + 1)) atTop (𝓝 (s0c * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)).const_mul s0c
  rw [mul_zero] at hg
  exact squeeze_zero (fun m => (scF_pos hs (m + 1)).le) (fun m => hb (m + 1)) hg

end

end

end ReputationExit.FA


/-! # FA9: Theorem 2 (1) fails: a counterexample family -/

namespace ReputationExit.FA

open ReputationExit.CN ReputationExit.CW ReputationExit.QA ReputationExit.HM
open MeasureTheory Set Filter Topology

theorem theorem_2_false : ¬ (∀ (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ),
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (1 / (1 + cstar) < mu →
            (E.markovPayoffs cs 1 p0).Nonempty ∧
            E.lowerMarkov cs 1 p0 = E.upperStackelberg 1 ∧
            (E.resp (PMF.pure cs)).Nonempty ∧ ∀ π ∈ E.resp (PMF.pure cs), 1 - η < E.surv π cs) ∧
          (mu < 1 / (1 + cstar) →
            (E.seqPayoffs cs 1 p0).Nonempty ∧ (E.markovPayoffs cs 1 p0).Nonempty ∧
            max (E.lowerSeq cs 1 p0) (E.upperMarkov cs 1 p0) < η)) := by
  intro H
  have hκ : ContinuousOn (kink (1 / 10 ^ 6) 100) (Set.Icc 0 (51 / 50)) ∧
      StrictMonoOn (kink (1 / 10 ^ 6) 100) (Set.Icc 0 (51 / 50)) ∧
      kink (1 / 10 ^ 6) 100 0 = 0 ∧ 1 < kink (1 / 10 ^ 6) 100 (51 / 50) :=
    ⟨(kink_cont _ _).continuousOn,
      (kink_strictMonoOn (by norm_num) (by norm_num)).mono Icc_subset_Ici_self,
      kink_zero _ _, by unfold kink; norm_num⟩
  obtain ⟨τbar, hτbar, ςbar, hςbar0, -, Hm⟩ := H (51 / 50) (by norm_num) (kink (1 / 10 ^ 6) 100)
    (qtail (1 / 2) KK) (3 / 4) 1 hκ one_ne_zero PF (1 / 2) (by norm_num)
  obtain ⟨τbar', hτbar', ςbar', hςbar0', -, Hp⟩ := theorem_2_markov_pooling (51 / 50) (by norm_num)
    (kink (1 / 10 ^ 6) 100) (qtail (1 / 2) KK) (3 / 4) 1 hκ one_ne_zero PF
  -- the variance
  set τm := min τbar τbar' with hτm
  have hτm0 : 0 < τm := lt_min hτbar hτbar'
  set s : ℝ := min (1 / 10 ^ 22) (τm / 512) with hsdef
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 / 10 ^ 22 := min_le_left _ _
  have hsτ : s ≤ τm / 512 := min_le_right _ _
  have hτlt : 256 * s ^ 2 < τm := by
    have : s ≤ 1 := hs1.trans (by norm_num)
    nlinarith
  have hτ1 : 256 * s ^ 2 ∈ Set.Ioo (0 : ℝ) τbar :=
    ⟨by positivity, lt_of_lt_of_le hτlt (min_le_left _ _)⟩
  have hτ2 : 256 * s ^ 2 ∈ Set.Ioo (0 : ℝ) τbar' :=
    ⟨by positivity, lt_of_lt_of_le hτlt (min_le_right _ _)⟩
  have hPF := PF_eq hs.le
  -- the survival bound
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, -⟩ :=
    Gs_A3 hs hs1 (s / 512) ⟨by positivity, by linarith⟩
  obtain ⟨ς0, hς0, Hsurv⟩ := nash_survival_upper (Gs s) hqc hpc hqpos hppos hqb hpb hqi hq1 hpi
    (cs := 1) one_pos (η := 1 / 202) (by norm_num)
  obtain ⟨L, hL, hLt⟩ := Gs_tail hs hs1
  -- the noise level
  have hε : 0 < min (min (ςbar (256 * s ^ 2)) (ςbar' (256 * s ^ 2))) (min ς0 (s / 256)) :=
    lt_min (lt_min (hςbar0 _ hτ1) (hςbar0' _ hτ2)) (lt_min hς0 (by positivity))
  obtain ⟨m, hm600, hmε⟩ := (((eventually_ge_atTop 600).and
    ((scF_tendsto hs).eventually (gt_mem_nhds hε))).exists)
  set ς := scF s (m + 1) with hςdef
  have hςpos : 0 < ς := scF_pos hs (m + 1)
  have hς1 : ς < ςbar (256 * s ^ 2) := lt_of_lt_of_le hmε (le_trans (min_le_left _ _) (min_le_left _ _))
  have hς2 : ς < ςbar' (256 * s ^ 2) := lt_of_lt_of_le hmε (le_trans (min_le_left _ _) (min_le_right _ _))
  have hς3 : ς < ς0 := lt_of_lt_of_le hmε (le_trans (min_le_right _ _) (min_le_left _ _))
  obtain ⟨hA3ς, y1, y2, y3, h12, h23, g1, g2, g3⟩ := Gs_cross hs hs1 m hm600
  have hvar := Gs_var_int hs hs1
  have hvarE := Gs_variance hs hs1
  have hcs := Gs_cstar hs hs1
  -- the theorem's conclusion
  have Hm' := Hm (256 * s ^ 2) hτ1 ς
  have Hp' := Hp (256 * s ^ 2) hτ2 ς
  rw [hPF] at Hm' Hp'
  obtain ⟨-, heq, -, -⟩ := (Hm' hA3ς hvar hvarE hςpos hς1 hcs (1 / 2) ⟨by norm_num, by norm_num⟩).1
    (by norm_num)
  obtain ⟨-, himg, hup⟩ := (Hp' hA3ς hvar hvarE hςpos hς2 hcs (1 / 2) ⟨by norm_num, by norm_num⟩)
    (by norm_num)
  -- the Markov gap
  have hκ1 : (Gs s).kappa 1 < 1 := by
    show kink (1 / 10 ^ 6) 100 1 < 1
    rw [kink_one]; norm_num
  have hsb : ∫ θ in Ici (1 / (1 + 1) - 1 / 202 : ℝ), (Gs s).p θ < 1 := by
    have e : (1 / (1 + 1) - 1 / 202 : ℝ) = 50 / 101 := by norm_num
    rw [e]; linarith
  have hgap := (theorem_2_markov_gap_of_sign_changes (Gs s) hςpos hA3ς hvar 1 one_pos hκ1 _ hsb
    y1 y2 y3 h12 h23 g1 g2 g3 (fun π hπ => Hsurv ς ⟨hςpos, hς3⟩ hA3ς
      (C := ({0, 1} : Set ℝ)) (by
        intro x hx
        rcases hx with rfl | rfl
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨zero_le_one, le_rfl⟩) _ π hπ)).2 (1 / 2) himg hup
  exact absurd heq (ne_of_lt hgap)

end ReputationExit.FA


open MeasureTheory Set Filter Topology ReputationExit in
theorem solution : ¬ (∀ (cmax : ℝ) (hcmax : 0 < cmax) (kappa q : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ),
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (1 / (1 + cstar) < mu →
            (E.markovPayoffs cs 1 p0).Nonempty ∧
            E.lowerMarkov cs 1 p0 = E.upperStackelberg 1 ∧
            (E.resp (PMF.pure cs)).Nonempty ∧ ∀ π ∈ E.resp (PMF.pure cs), 1 - η < E.surv π cs) ∧
          (mu < 1 / (1 + cstar) →
            (E.seqPayoffs cs 1 p0).Nonempty ∧ (E.markovPayoffs cs 1 p0).Nonempty ∧
            max (E.lowerSeq cs 1 p0) (E.upperMarkov cs 1 p0) < η)) :=
  ReputationExit.FA.theorem_2_false
