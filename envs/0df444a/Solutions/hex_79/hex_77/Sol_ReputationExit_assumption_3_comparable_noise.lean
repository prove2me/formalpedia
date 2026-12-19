-- Prove2me | solution 1 for ReputationExit.assumption_3_comparable_noise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:20:57.503098+00:00
-- url     : https://prove2.me/submissions/f9232a3c-cf3b-4341-a194-0bb6a5ebc70c

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Theorems.hex_39.hex_09.Thm_ReputationExit_assumption_3_second_order_monotone

set_option autoImplicit false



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
# First-order dominance of the posterior for score-bounded priors and noise comparable to `e^{-|e|}`
-/

namespace ReputationExit.FX

open MeasureTheory Set Filter Topology Real Metric

noncomputable section

/-- The algebraic core of the dominance estimate. -/
lemma alg {X Y Z aX aY W pq S ς G0 K ρ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : Z = X + Y)
    (hς : 0 < ς) (hS : 0 ≤ S) (hρ : 1 ≤ ρ) (hSς : S * ς ≤ 1 / (16 * ρ))
    (hG0 : 0 ≤ G0) (hG0' : G0 ≤ 1 / (48 * ρ ^ 2)) (hK : 0 ≤ K) (hK' : K ≤ 4 * ρ)
    (hW : 0 ≤ W) (hXW : X ≤ 4 / 3 * ς * W) (hWpq : W ≤ 3 * ρ * pq)
    (haX : |aX| ≤ S * X + G0 * W) (haY : |aY| ≤ S * Y + G0 * (K * Z / ς)) :
    |aX| * Y + X * |aY| ≤ pq * Z := by
  have hρ0 : 0 < ρ := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hYZ : Y ≤ Z := by linarith
  have hXZ : X ≤ Z := by linarith
  set T := W * Z
  have hT : 0 ≤ T := mul_nonneg hW hZ0
  -- 2 S X Y ≤ T / (6ρ)
  have h1 : S * X * Y + X * (S * Y) ≤ T / (6 * ρ) := by
    have a : S * X * Y ≤ S * (4 / 3 * ς * W) * Z := by
      have := mul_le_mul hXW hYZ hY (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left this hS]
    have b : S * ς * T ≤ T / (16 * ρ) := by
      have := mul_le_mul_of_nonneg_right hSς hT
      calc S * ς * T ≤ 1 / (16 * ρ) * T := this
        _ = T / (16 * ρ) := by ring
    have c : S * (4 / 3 * ς * W) * Z = 4 / 3 * (S * ς * T) := by simp only [T]; ring
    have d : T / (16 * ρ) * (8 / 3) = T / (6 * ρ) := by field_simp; ring
    nlinarith
  have h2 : G0 * W * Y ≤ T / (48 * ρ) := by
    have a : G0 * W * Y ≤ G0 * T := by
      simp only [T]; nlinarith [mul_le_mul_of_nonneg_left hYZ (mul_nonneg hG0 hW)]
    have b : G0 * T ≤ 1 / (48 * ρ ^ 2) * T := mul_le_mul_of_nonneg_right hG0' hT
    have c : 1 / (48 * ρ ^ 2) * T ≤ T / (48 * ρ) := by
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_left hT (by positivity) (by nlinarith)
    linarith
  have h3 : X * (G0 * (K * Z / ς)) ≤ T / (9 * ρ) := by
    have a : X * (G0 * (K * Z / ς)) ≤ 4 / 3 * ς * W * (G0 * (K * Z / ς)) :=
      mul_le_mul_of_nonneg_right hXW (by positivity)
    have e : 4 / 3 * ς * W * (G0 * (K * Z / ς)) = 4 / 3 * G0 * K * T := by
      simp only [T]; field_simp
    have b : G0 * K ≤ 1 / (48 * ρ ^ 2) * (4 * ρ) :=
      mul_le_mul hG0' hK' hK (by positivity)
    have c : 1 / (48 * ρ ^ 2) * (4 * ρ) = 1 / (12 * ρ) := by field_simp; ring
    have d : 4 / 3 * (1 / (12 * ρ)) * T = T / (9 * ρ) := by field_simp; ring
    rw [e] at a
    have := mul_le_mul_of_nonneg_right b hT
    rw [c] at this
    nlinarith
  have hsum : |aX| * Y + X * |aY| ≤ 43 * T / (144 * ρ) := by
    have u1 : |aX| * Y ≤ (S * X + G0 * W) * Y := mul_le_mul_of_nonneg_right haX hY
    have u2 : X * |aY| ≤ X * (S * Y + G0 * (K * Z / ς)) := mul_le_mul_of_nonneg_left haY hX
    have e : 43 * T / (144 * ρ) = T / (6 * ρ) + T / (48 * ρ) + T / (9 * ρ) := by
      field_simp; ring
    nlinarith
  have hfin : 43 * T / (144 * ρ) ≤ pq * Z := by
    have : T ≤ 3 * ρ * pq * Z := by simp only [T]; exact mul_le_mul_of_nonneg_right hWpq hZ0
    rw [div_le_iff₀ (by positivity)]
    have hpq : 0 ≤ pq * Z := by
      have : 0 ≤ 3 * ρ * pq := hW.trans hWpq
      have : 0 ≤ pq := by nlinarith
      positivity
    nlinarith
  linarith

section main

variable {p p' g q q' : ℝ → ℝ} {Q' ς c1 c2 S P G0 : ℝ}

variable (hpi : Integrable p) (hp : ∀ t, 0 < p t) (hpd : ∀ t, HasDerivAt p (p' t) t)
  (hpP : ∀ t, p t ≤ P) (hg : ∀ t, 0 ≤ g t) (hgi : Integrable g) (hG : ∫ t, g t ≤ G0)
  (hb : ∀ t, |p' t| ≤ (S + g t) * p t)
  (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
  (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))
  (hS : 0 ≤ S) (hSς : S * ς ≤ 1 / (16 * (c2 / c1))) (hG0 : G0 ≤ 1 / (48 * (c2 / c1) ^ 2))

include hc1 hlo hhi in
lemma rho_ge : 1 ≤ c2 / c1 := by
  have h := (hlo 0).trans (hhi 0)
  simp only [abs_zero, neg_zero, exp_zero, mul_one] at h
  rw [le_div_iff₀ hc1]; linarith

include hpi hpd hpP hg hgi hG hb hqd hc1 hlo hhi in
/-- `|∫_s p' q| ≤ S ∫_s p q + G0 M` when the weights are at most `M` on `s`. -/
lemma absInt (s : Set ℝ) (hs : MeasurableSet s) (x M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ s, p t * q ((x - t) / ς) ≤ M) :
    |∫ t in s, p' t * q ((x - t) / ς)| ≤ S * (∫ t in s, p t * q ((x - t) / ς)) + G0 * M := by
  have hqc := q_cont hqd
  have hint := p'q_int hpi hpd hpP hg hgi hb hqd hc1 hlo hhi (ς := ς) x
  have hpq := pq_int hpi hqc hc1 hlo hhi (ς := ς) x
  have hbd : Integrable (fun t => S * (p t * q ((x - t) / ς)) + M * g t) (volume.restrict s) :=
    ((hpq.const_mul S).add (hgi.const_mul M)).integrableOn
  calc |∫ t in s, p' t * q ((x - t) / ς)| ≤ ∫ t in s, |p' t * q ((x - t) / ς)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ t in s, (S * (p t * q ((x - t) / ς)) + M * g t) := by
        refine setIntegral_mono_on hint.abs.integrableOn hbd hs (fun t ht => ?_)
        have hq0 := (q_pos hc1 hlo ((x - t) / ς)).le
        rw [abs_mul, abs_of_nonneg hq0]
        have h1 : |p' t| * q ((x - t) / ς) ≤ (S + g t) * p t * q ((x - t) / ς) :=
          mul_le_mul_of_nonneg_right (hb t) hq0
        have h2 : g t * (p t * q ((x - t) / ς)) ≤ g t * M :=
          mul_le_mul_of_nonneg_left (hM t ht) (hg t)
        nlinarith
    _ = S * (∫ t in s, p t * q ((x - t) / ς)) + M * ∫ t in s, g t := by
        rw [integral_add (hpq.const_mul S).integrableOn (hgi.const_mul M).integrableOn,
          integral_const_mul, integral_const_mul]
    _ ≤ S * (∫ t in s, p t * q ((x - t) / ς)) + G0 * M := by
        have h1 := setIntegral_le_integral (s := s) hgi (Eventually.of_forall hg)
        nlinarith [mul_le_mul_of_nonneg_left (h1.trans hG) hM0]

lemma ZZ_eq (hpq : ∀ x, Integrable (fun t => p t * q ((x - t) / ς))) (x θ : ℝ) :
    ZZ p q ς x = NN p q ς x θ + UU p q ς x θ := by
  rw [ZZ, NN, UU, ← compl_Iic, integral_add_compl measurableSet_Iic (hpq x)]

include hpi hp hpd hpP hg hgi hG hb hqd hq'b hς hc1 hlo hhi hS hSς hG0 in
/-- **First-order dominance.** The posterior probability of `{θ' ≤ θ}` is antitone in the signal. -/
theorem fosd_antitone (θ : ℝ) : Antitone (fun x => NN p q ς x θ / ZZ p q ς x) := by
  have hρ := rho_ge hc1 hlo hhi
  have hc2 := c2_pos hc1 hlo hhi
  have hG00 : 0 ≤ G0 := (integral_nonneg hg).trans hG
  have hSς4 : S * ς ≤ 1 / 4 := hSς.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have hG1 : G0 ≤ 1 / 48 := hG0.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have hrat := ratio_le hpd hp hg hgi hG hb
  have hqc := q_cont hqd
  have hpq : ∀ x, Integrable (fun t => p t * q ((x - t) / ς)) :=
    fun x => pq_int hpi hqc hc1 hlo hhi (ς := ς) x
  have he1 : exp G0 ≤ 3 :=
    (exp_le_exp.2 (by linarith : G0 ≤ 1)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have he2 : exp (5 / 4 + G0) ≤ 8 := by
    have : exp (5 / 4 + G0) ≤ exp 1 * exp 1 := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    have h := Real.exp_one_lt_d9
    have h0 := exp_pos 1
    nlinarith
  set ρ := c2 / c1 with hρdef
  set K := c2 / c1 * exp (5 / 4 + G0) / 2 with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hK4 : K ≤ 4 * ρ := by rw [hKdef]; nlinarith
  set A := fun x => ∫ t in Iic θ, p' t * q ((x - t) / ς)
  set B := fun x => ∫ t in Ioi θ, p' t * q ((x - t) / ς)
  set w := fun x => p θ * q ((x - θ) / ς)
  have hN : ∀ x, HasDerivAt (fun x => NN p q ς x θ) (-(w x) + A x) x := by
    intro x
    have := hasDerivAt_wint hpi hp hqd hq'b hς hc1 hlo hhi (Iic θ) x
    rw [ibp_Iic hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi x θ] at this
    exact this
  have hU : ∀ x, HasDerivAt (fun x => UU p q ς x θ) (w x + B x) x := by
    intro x
    have := hasDerivAt_wint hpi hp hqd hq'b hς hc1 hlo hhi (Ioi θ) x
    rw [ibp_Ioi hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi x θ] at this
    exact this
  have hZf : (fun x => ZZ p q ς x) = fun x => NN p q ς x θ + UU p q ς x θ :=
    funext fun x => ZZ_eq hpq x θ
  have hZ : ∀ x, HasDerivAt (fun x => ZZ p q ς x) ((-(w x) + A x) + (w x + B x)) x := by
    intro x; rw [hZf]; exact (hN x).add (hU x)
  have hZpos : ∀ x, 0 < ZZ p q ς x := by
    intro x
    have h := sup_le_ZZ hp hpi hqc hc1 hlo hhi hrat hς hS hSς4 x x
    have h1 : 0 < p x * q ((x - x) / ς) := mul_pos (hp x) (q_pos hc1 hlo _)
    have h2 : 0 < c2 / c1 * exp (5 / 4 + G0) / (2 * ς) := by positivity
    by_contra hcon
    push Not at hcon
    nlinarith
  have hNn : ∀ x, 0 ≤ NN p q ς x θ := fun x =>
    setIntegral_nonneg measurableSet_Iic fun t _ => mul_nonneg (hp t).le (q_pos hc1 hlo _).le
  have hUn : ∀ x, 0 ≤ UU p q ς x θ := fun x =>
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (hp t).le (q_pos hc1 hlo _).le
  have key : ∀ x, |A x| * UU p q ς x θ + NN p q ς x θ * |B x| ≤ w x * ZZ p q ς x := by
    intro x
    have hKZ : ∀ t, p t * q ((x - t) / ς) ≤ K * ZZ p q ς x / ς := fun t =>
      (sup_le_ZZ hp hpi hqc hc1 hlo hhi hrat hς hS hSς4 x t).trans_eq (by rw [hKdef]; ring)
    have hKZ0 : 0 ≤ K * ZZ p q ς x / ς := by have := hZpos x; positivity
    rcases le_total θ x with hθ | hθ
    · set W := p θ * exp G0 * c2 * exp (-((x - θ) / ς)) with hW
      have hW0 : 0 ≤ W := by have := hp θ; positivity
      have hwl : W ≤ 3 * ρ * w x := by
        have hq := hlo ((x - θ) / ς)
        rw [abs_of_nonneg (div_nonneg (by linarith) hς.le)] at hq
        have e : W = exp G0 * ρ * (p θ * (c1 * exp (-((x - θ) / ς)))) := by
          rw [hW, hρdef]; field_simp
        rw [e]
        have h1 : p θ * (c1 * exp (-((x - θ) / ς))) ≤ w x :=
          mul_le_mul_of_nonneg_left hq (hp θ).le
        have h2 : 0 ≤ p θ * (c1 * exp (-((x - θ) / ς))) := by have := hp θ; positivity
        have h3 : 0 ≤ ρ := by linarith
        calc exp G0 * ρ * (p θ * (c1 * exp (-((x - θ) / ς))))
            ≤ 3 * ρ * (p θ * (c1 * exp (-((x - θ) / ς)))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he1 h3) h2
          _ ≤ 3 * ρ * w x := mul_le_mul_of_nonneg_left h1 (by linarith)
      have haX := absInt hpi hpd hpP hg hgi hG hb hqd hc1 hlo hhi (Iic θ) measurableSet_Iic x W hW0
        (fun t ht => supA hp hc1 hlo hhi hrat hς hSς4 hθ ht)
      have haY := absInt hpi hpd hpP hg hgi hG hb hqd hc1 hlo hhi (Ioi θ) measurableSet_Ioi x
        (K * ZZ p q ς x / ς) hKZ0 (fun t _ => hKZ t)
      have := alg (hNn x) (hUn x) (ZZ_eq hpq x θ) hς hS hρ hSς hG00 hG0 hK0 hK4 hW0
        (NN_le hp hpi hqc hc1 hlo hhi hrat hς hSς4 hθ) hwl haX haY
      exact this
    · set W := p θ * exp G0 * c2 * exp (-((θ - x) / ς)) with hW
      have hW0 : 0 ≤ W := by have := hp θ; positivity
      have hwl : W ≤ 3 * ρ * w x := by
        have hq := hlo ((x - θ) / ς)
        rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hς.le),
          show -((x - θ) / ς) = (θ - x) / ς by ring] at hq
        have e : W = exp G0 * ρ * (p θ * (c1 * exp (-((θ - x) / ς)))) := by
          rw [hW, hρdef]; field_simp
        rw [e]
        have h1 : p θ * (c1 * exp (-((θ - x) / ς))) ≤ w x :=
          mul_le_mul_of_nonneg_left hq (hp θ).le
        have h2 : 0 ≤ p θ * (c1 * exp (-((θ - x) / ς))) := by have := hp θ; positivity
        have h3 : 0 ≤ ρ := by linarith
        calc exp G0 * ρ * (p θ * (c1 * exp (-((θ - x) / ς))))
            ≤ 3 * ρ * (p θ * (c1 * exp (-((θ - x) / ς)))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he1 h3) h2
          _ ≤ 3 * ρ * w x := mul_le_mul_of_nonneg_left h1 (by linarith)
      have haX := absInt hpi hpd hpP hg hgi hG hb hqd hc1 hlo hhi (Ioi θ) measurableSet_Ioi x W hW0
        (fun t ht => supB hp hc1 hlo hhi hrat hς hSς4 hθ (le_of_lt ht))
      have haY := absInt hpi hpd hpP hg hgi hG hb hqd hc1 hlo hhi (Iic θ) measurableSet_Iic x
        (K * ZZ p q ς x / ς) hKZ0 (fun t _ => hKZ t)
      have := alg (hUn x) (hNn x) (by rw [ZZ_eq hpq x θ]; ring) hς hS hρ hSς hG00 hG0 hK0 hK4 hW0
        (UU_le hp hpi hqc hc1 hlo hhi hrat hς hSς4 hθ) hwl haX haY
      linarith
  have hF : ∀ x, HasDerivAt (fun x => NN p q ς x θ / ZZ p q ς x)
      (((-(w x) + A x) * ZZ p q ς x - NN p q ς x θ * ((-(w x) + A x) + (w x + B x))) /
        ZZ p q ς x ^ 2) x :=
    fun x => (hN x).div (hZ x) (hZpos x).ne'
  refine antitone_of_deriv_nonpos (fun x => (hF x).differentiableAt) (fun x => ?_)
  rw [(hF x).deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have hk := key x
  have e : (-(w x) + A x) * ZZ p q ς x - NN p q ς x θ * ((-(w x) + A x) + (w x + B x)) =
      -(w x * ZZ p q ς x) + A x * UU p q ς x θ - NN p q ς x θ * B x := by
    rw [ZZ_eq hpq x θ]; ring
  rw [e]
  have h1 : A x * UU p q ς x θ ≤ |A x| * UU p q ς x θ :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (hUn x)
  have h2 : -(NN p q ς x θ * B x) ≤ NN p q ς x θ * |B x| := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) (hNn x)
  linarith

end main

end

end ReputationExit.FX



namespace ReputationExit.A3XAux

open MeasureTheory Set Filter Topology Real

noncomputable section

/-- Regularity of a noise density used to verify Assumption 3 (no log-concavity). -/
structure NoiseRegX (q q' : ℝ → ℝ) (Q Q' : ℝ) : Prop where
  cont : Continuous q
  pos : ∀ e, 0 < q e
  le : ∀ e, q e ≤ Q
  int : Integrable q
  one : ∫ e, q e = 1
  symm : ∀ e, q (-e) = q e
  deriv : ∀ e, HasDerivAt q (q' e) e
  dcont : Continuous q'
  dle : ∀ e, |q' e| ≤ Q'

variable (G : RegimeGame) {ς : ℝ}

section
variable {G} {q q' : ℝ → ℝ} {Q Q' : ℝ} (hN : NoiseRegX q q' Q Q') (hq : G.q = q) (hpos : ∀ θ, 0 < G.p θ)
  (hpc : Continuous G.p) (hpi : Integrable G.p)
include hq

omit hq in
include hN in
lemma qs_cont (ς x : ℝ) : Continuous (fun θ : ℝ => q ((x - θ) / ς)) :=
  hN.cont.comp ((continuous_const.sub continuous_id).div_const ς)

omit hq in
include hN in
lemma qsd_int (hς : 0 < ς) (θ : ℝ) : Integrable (fun t => q ((t - θ) / ς) / ς) :=
  (((hN.int.comp_div hς.ne').comp_sub_right θ)).div_const ς

lemma pw_eq (x θ : ℝ) : G.postWeight ς x θ = G.p θ * q ((x - θ) / ς) := by
  show G.p θ * G.q ((x - θ) / ς) = _; rw [hq]

include hN hpos in
lemma pw_pos (x θ : ℝ) : 0 < G.postWeight ς x θ := by
  rw [pw_eq hq]; exact mul_pos (hpos θ) (hN.pos _)

include hN hpi in
lemma pw_int (x : ℝ) : Integrable (G.postWeight ς x) := by
  have : Integrable (fun θ => G.p θ * q ((x - θ) / ς)) :=
    hpi.mul_bdd (qs_cont hN ς x).aestronglyMeasurable (Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_pos (hN.pos _)]; exact hN.le _)
  refine this.congr (Eventually.of_forall fun θ => ?_)
  rw [pw_eq hq]

include hN hpc in
lemma pw_cont (x : ℝ) : Continuous (G.postWeight ς x) := by
  have : Continuous (fun θ => G.p θ * q ((x - θ) / ς)) := hpc.mul (qs_cont hN ς x)
  refine this.congr (fun θ => ?_)
  rw [pw_eq hq]

include hN hpos hpi in
lemma Z_pos (x : ℝ) : 0 < ∫ t, G.postWeight ς x t := by
  rw [integral_pos_iff_support_of_nonneg (fun θ => (pw_pos hN hq hpos x θ).le)
    (pw_int hN hq hpi x)]
  have : Function.support (G.postWeight ς x) = univ := by
    ext θ; simp [(pw_pos (ς := ς) hN hq hpos x θ).ne']
  rw [this]; simp

include hN hpos hpi in
lemma post_pos (x θ : ℝ) : 0 < G.postDensity ς x θ :=
  div_pos (pw_pos hN hq hpos x θ) (Z_pos hN hq hpos hpi x)

include hN hpi in
lemma post_int (x : ℝ) : Integrable (G.postDensity ς x) :=
  (pw_int hN hq hpi x).div_const _

include hN hpos hpi in
lemma post_one (x : ℝ) : ∫ θ, G.postDensity ς x θ = 1 := by
  unfold RegimeGame.postDensity
  rw [integral_div]; exact div_self (Z_pos hN hq hpos hpi x).ne'

include hN hpc in
lemma post_cont (x : ℝ) : Continuous (G.postDensity ς x) :=
  (pw_cont hN hq hpc x).div_const _

include hN in
lemma post_diff (hpd : Differentiable ℝ G.p) (x : ℝ) :
    Differentiable ℝ (G.postDensity ς x) := by
  have hqd : Differentiable ℝ q := fun e => (hN.deriv e).differentiableAt
  have h : Differentiable ℝ (fun θ => G.p θ * q ((x - θ) / ς)) :=
    hpd.mul (hqd.comp ((differentiable_const _ |>.sub differentiable_id).div_const ς))
  have e : G.postDensity ς x = fun θ => G.p θ * q ((x - θ) / ς) / ∫ t, G.postWeight ς x t := by
    funext θ; unfold RegimeGame.postDensity; rw [pw_eq hq]
  rw [e]; exact h.div_const _


include hN hpi in
lemma K_int (x t : ℝ) :
    Integrable (fun θ => q ((t - θ) / ς) / ς * G.postDensity ς x θ) :=
  (post_int hN hq hpi x).bdd_mul ((qs_cont hN ς t).div_const ς).aestronglyMeasurable
    (Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_div]
      exact div_le_div_of_nonneg_right (by rw [abs_of_pos (hN.pos _)]; exact hN.le _)
        (abs_nonneg _) |>.trans (le_refl _))

lemma sd_eq (x t : ℝ) : G.secondDensity ς x t =
    ∫ θ, q ((t - θ) / ς) / ς * G.postDensity ς x θ := by
  show ∫ θ, G.q ((t - θ) / ς) / ς * G.postDensity ς x θ = _
  rw [hq]

include hN hpos hpi in
lemma sd_pos (hς : 0 < ς) (x t : ℝ) : 0 < G.secondDensity ς x t := by
  rw [sd_eq hq]
  have hp : ∀ θ, 0 < q ((t - θ) / ς) / ς * G.postDensity ς x θ := fun θ =>
    mul_pos (div_pos (hN.pos _) hς) (post_pos hN hq hpos hpi x θ)
  rw [integral_pos_iff_support_of_nonneg (fun θ => (hp θ).le) (K_int hN hq hpi x t)]
  have : Function.support (fun θ => q ((t - θ) / ς) / ς * G.postDensity ς x θ) = univ := by
    ext θ; simp only [Function.mem_support, mem_univ, iff_true]; exact (hp θ).ne'
  rw [this]; simp

include hN hpos hpi hpc in
lemma sd_diff (hς : 0 < ς) (x : ℝ) : Differentiable ℝ (G.secondDensity ς x) := by
  have e : G.secondDensity ς x = fun t => ∫ θ, q ((t - θ) / ς) / ς * G.postDensity ς x θ := by
    funext t; exact sd_eq hq x t
  rw [e]
  intro x0
  have hF' : ∀ x' θ, HasDerivAt (fun x' => q ((x' - θ) / ς) / ς * G.postDensity ς x θ)
      (q' ((x' - θ) / ς) * (1 / ς) / ς * G.postDensity ς x θ) x' := by
    intro x' θ
    have ha : HasDerivAt (fun x' : ℝ => (x' - θ) / ς) (1 / ς) x' := by
      simpa using ((hasDerivAt_id x').sub_const θ).div_const ς
    exact (((hN.deriv _).comp x' ha).div_const ς).mul_const _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := x0)
    (F := fun x' θ => q ((x' - θ) / ς) / ς * G.postDensity ς x θ)
    (F' := fun x' θ => q' ((x' - θ) / ς) * (1 / ς) / ς * G.postDensity ς x θ)
    (bound := fun θ => Q' / ς / ς * G.postDensity ς x θ) univ_mem
    (Eventually.of_forall fun x' => (K_int hN hq hpi x x').aestronglyMeasurable)
    (K_int hN hq hpi x x0)
    ?_ ?_ ((post_int hN hq hpi x).const_mul _) (Eventually.of_forall fun θ x' _ => hF' x' θ)
  · exact h.2.differentiableAt
  · have hc : Continuous (fun θ => q' ((x0 - θ) / ς)) :=
      hN.dcont.comp ((continuous_const.sub continuous_id).div_const ς)
    exact ((hc.mul_const _).div_const _ |>.mul (post_cont hN hq hpc x)).aestronglyMeasurable
  · refine Eventually.of_forall fun θ x' _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (post_pos hN hq hpos hpi x θ), abs_div, abs_mul,
      abs_of_pos (show (0:ℝ) < 1 / ς by positivity), abs_of_pos hς]
    have h1 := hN.dle ((x' - θ) / ς)
    have hp := (post_pos (ς := ς) hN hq hpos hpi x θ).le
    have : |q' ((x' - θ) / ς)| * (1 / ς) / ς ≤ Q' / ς / ς := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 hς.le) hς.le
    exact mul_le_mul_of_nonneg_right this hp



lemma cdf_eq (x θ : ℝ) :
    G.condCdfTheta ς x θ = FX.NN G.p q ς x θ / FX.ZZ G.p q ς x := by
  unfold RegimeGame.condCdfTheta RegimeGame.postDensity FX.NN FX.ZZ
  rw [integral_div]
  congr 1
  · congr 1; funext t; rw [pw_eq hq]
  · congr 1; funext t; rw [pw_eq hq]

end

/-- **Assumption 3 for noise comparable to `e^{-|e|}` and score-bounded priors.** -/
theorem main (q q' : ℝ → ℝ) (Q' c1 c2 : ℝ) (hqd : ∀ e, HasDerivAt q (q' e) e)
    (hq'c : Continuous q') (hq'le : ∀ e, |q' e| ≤ Q') (hc1 : 0 < c1)
    (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))
    (hqi : Integrable q) (hq1 : ∫ e, q e = 1) (hqs : ∀ e, q (-e) = q e)
    (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ) (p p' g : ℝ → ℝ) (S G0 ς : ℝ)
    (hς : 0 < ς) (hpd : ∀ t, HasDerivAt p (p' t) t) (hpos : ∀ t, 0 < p t)
    (hbdd : BddAbove (Set.range p)) (hpi : Integrable p) (hp1 : ∫ t, p t = 1)
    (hsym : ∀ x, p (mu + x) = p (mu - x)) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1)
    (hg : ∀ t, 0 ≤ g t) (hgi : Integrable g) (hG : ∫ t, g t ≤ G0)
    (hb : ∀ t, |p' t| ≤ (S + g t) * p t) (hS : 0 ≤ S)
    (hSς : S * ς ≤ 1 / (16 * (c2 / c1))) (hG0 : G0 ≤ 1 / (48 * (c2 / c1) ^ 2)) :
    (⟨cmax, hcmax, kappa, mu, p, q⟩ : RegimeGame).Assumption3 ς := by
  have hN : NoiseRegX q q' c2 Q' := ⟨FX.q_cont hqd, FX.q_pos hc1 hlo, FX.q_le hc1 hlo hhi, hqi,
    hq1, hqs, hqd, hq'c, hq'le⟩
  set G : RegimeGame := ⟨cmax, hcmax, kappa, mu, p, q⟩ with hGdef
  have hq : G.q = q := rfl
  obtain ⟨P, hP⟩ := hbdd
  have hpP : ∀ t, p t ≤ P := fun t => hP ⟨t, rfl⟩
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have hpd' : Differentiable ℝ G.p := fun t => (hpd t).differentiableAt
  have hpos' : ∀ θ, 0 < G.p θ := hpos
  have hpi' : Integrable G.p := hpi
  have hF : ∀ θ, Antitone (fun x => G.condCdfTheta ς x θ) := by
    intro θ
    have h := FX.fosd_antitone hpi hpos hpd hpP hg hgi hG hb hqd hq'le hς hc1 hlo hhi hS hSς hG0 θ
    intro x y hxy
    show G.condCdfTheta ς y θ ≤ G.condCdfTheta ς x θ
    rw [cdf_eq hq, cdf_eq hq]
    exact h hxy
  have h2 := (assumption_3_second_order_monotone G ς hς hN.cont hpc (fun e => (hN.pos e).le)
    (fun t => (hpos t).le) ⟨c2, by rintro _ ⟨e, rfl⟩; exact hN.le e⟩ hN.int hpi hF).2
  exact ⟨hN.cont, hpc, hN.pos, hpos', ⟨c2, by rintro _ ⟨e, rfl⟩; exact hN.le e⟩, ⟨P, hP⟩, hN.int,
    hN.one, hpi', hp1, hN.symm, hsym, hmu, post_pos hN hq hpos' hpi', post_diff hN hq hpd',
    hF, sd_pos hN hq hpos' hpi' hς, sd_diff hN hq hpos' hpc hpi' hς, h2⟩

end

end ReputationExit.A3XAux


open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (q q' : ℝ → ℝ) (Q' c1 c2 : ℝ) (hqd : ∀ e, HasDerivAt q (q' e) e)
    (hq'c : Continuous q') (hq'le : ∀ e, |q' e| ≤ Q') (hc1 : 0 < c1)
    (hlo : ∀ e, c1 * Real.exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * Real.exp (-|e|))
    (hqi : Integrable q) (hq1 : ∫ e, q e = 1) (hqs : ∀ e, q (-e) = q e)
    (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ) (p p' g : ℝ → ℝ) (S G0 ς : ℝ)
    (hς : 0 < ς) (hpd : ∀ t, HasDerivAt p (p' t) t) (hpos : ∀ t, 0 < p t)
    (hbdd : BddAbove (Set.range p)) (hpi : Integrable p) (hp1 : ∫ t, p t = 1)
    (hsym : ∀ x, p (mu + x) = p (mu - x)) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1)
    (hg : ∀ t, 0 ≤ g t) (hgi : Integrable g) (hG : ∫ t, g t ≤ G0)
    (hb : ∀ t, |p' t| ≤ (S + g t) * p t) (hS : 0 ≤ S)
    (hSς : S * ς ≤ 1 / (16 * (c2 / c1))) (hG0 : G0 ≤ 1 / (48 * (c2 / c1) ^ 2)) :
    (⟨cmax, hcmax, kappa, mu, p, q⟩ : RegimeGame).Assumption3 ς :=
  ReputationExit.A3XAux.main q q' Q' c1 c2 hqd hq'c hq'le hc1 hlo hhi hqi hq1 hqs cmax hcmax kappa mu p p' g S G0 ς hς hpd hpos hbdd hpi hp1 hsym hmu hg hgi hG hb hS hSς hG0
