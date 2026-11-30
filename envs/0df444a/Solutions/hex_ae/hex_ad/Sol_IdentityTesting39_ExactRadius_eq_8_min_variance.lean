-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.eq_8_min_variance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:31:56.152873+00:00
-- url     : https://prove2.me/submissions/fe75c113-5687-4416-bebe-8bf157e6495b

import Definitions.hex_15.hex_ec.Def_IdentityTesting39_ExactRadius_ScalarMoments

open MeasureTheory
open IdentityTesting39.ExactRadius
namespace EQ48b

lemma alg (q r d e V W : ℝ) (hq : 0 < q) (hr : r = q - d + e) (hd0 : 0 ≤ d) (hdq : d ≤ q)
    (he : 0 ≤ e) (hdqe : d = q → e = 0) (hV : V = W - (r - q)^2)
    (hW : ∀ α β γ : ℝ, (∀ u : ℝ, 0 ≤ u → α * max (u-q) 0 + β * max (q-u) 0 + γ ≤ (u-q)^2) →
      α*e + β*d + γ ≤ W) :
    4*d*e ≤ minimumVariance q r d e ∧ minimumVariance q r d e ≤ V ∧
    (d+e ≤ q → minimumVariance q r d e = 4*d*e) ∧
    (q ≤ d+e → d < q → minimumVariance q r d e = r^2*d/(q-d)) ∧
    (d = q → r = 0 ∧ e = 0 ∧ minimumVariance q r d e = 0) ∧
    (d+e = q → d < q → 4*d*e = r^2*d/(q-d)) := by
  -- general lower bound V ≥ 4de
  have hV1 : 4*d*e ≤ V := by
    have h := hW (2*(d+e)) (2*(d+e)) (-(d+e)^2) (by
      intro u _
      rcases le_total u q with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        nlinarith [sq_nonneg (q - u - (d+e))]
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        nlinarith [sq_nonneg (u - q - (d+e))])
    rw [hV, hr]; nlinarith
  have hbd : d + e = q → d < q → 4*d*e = r^2*d/(q-d) := by
    intro h1 h2
    have : q - d ≠ 0 := by linarith
    rw [eq_div_iff this, hr]
    have : e = q - d := by linarith
    subst this; ring
  have hV2 : q ≤ d + e → 0 < d → d < q → r^2*d/(q-d) ≤ V := by
    intro h1 h2 h3
    have hqd : 0 < q - d := by linarith
    set s := q*e/(q-d) with hs
    have hsq : q ≤ s := by rw [hs, le_div_iff₀ hqd]; nlinarith
    have h := hW (2*s) ((q^2+s^2)/q) (-s^2) (by
      intro u hu
      rcases le_total u q with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        have key : 0 ≤ (q*(q-u) - s^2)*((q-u) - q) := by
          apply mul_nonneg_of_nonpos_of_nonpos
          · nlinarith
          · linarith
        have : (q^2+s^2)/q * (q-u) = ((q^2+s^2)*(q-u))/q := by ring
        rw [this]
        have : ((q^2+s^2)*(q-u))/q ≤ (u-q)^2 + s^2 := by
          rw [div_le_iff₀ hq]; nlinarith
        linarith
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        nlinarith [sq_nonneg (u - q - s)])
    have hval : 2*s*e + (q^2+s^2)/q*d + -s^2 - (r-q)^2 = r^2*d/(q-d) := by
      rw [hs, hr]; field_simp; ring
    rw [hV]; linarith
  unfold minimumVariance
  refine ⟨?_, ?_, ?_, ?_, ?_, hbd⟩
  · split_ifs with h1 h2
    · rcases h1 with h1 | h1
      · rw [h1]; simp
      · rw [hdqe h1]; simp
    · exact le_refl _
    · push Not at h1 h2
      have hd : 0 < d := lt_of_le_of_ne hd0 (Ne.symm h1.1)
      have hdq' : d < q := lt_of_le_of_ne hdq h1.2
      have hqd : 0 < q - d := by linarith
      rw [le_div_iff₀ hqd, hr]; nlinarith [sq_nonneg (q - d - e)]
  · split_ifs with h1 h2
    · linarith [hV1, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hd0) he]
    · exact hV1
    · push Not at h1 h2
      exact hV2 h2.le (lt_of_le_of_ne hd0 (Ne.symm h1.1)) (lt_of_le_of_ne hdq h1.2)
  · intro h
    split_ifs with h1
    · rcases h1 with h1 | h1
      · rw [h1]; simp
      · rw [hdqe h1]; simp
    · rfl
  · intro h1 h2
    split_ifs with h3 h4
    · rcases h3 with h3 | h3
      · rw [h3]; simp
      · exact absurd h3 (ne_of_lt h2)
    · exact hbd (le_antisymm h4 h1) h2
    · rfl
  · intro h
    have he0 := hdqe h
    refine ⟨by rw [hr, h, he0]; ring, he0, ?_⟩
    rw [if_pos (Or.inr h)]

end EQ48b

namespace EQ48c

variable {μ : Measure ℝ}

lemma int_id (hμ : NonnegativeSecondMomentLaw μ) : Integrable (fun u : ℝ => u) μ := by
  obtain ⟨hP, _, h2⟩ := hμ
  refine Integrable.mono' (h2.add (integrable_const (1:ℝ))) measurable_id.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun u => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [abs_nonneg u, sq_abs u, sq_nonneg (|u| - 1)]

lemma int_sq_sub (hμ : NonnegativeSecondMomentLaw μ) (c : ℝ) :
    Integrable (fun u : ℝ => (u - c)^2) μ := by
  have h1 := int_id hμ
  obtain ⟨hP, _, h2⟩ := hμ
  have : (fun u : ℝ => (u - c)^2) = fun u => u^2 + (-2*c) * u + c^2 := by ext u; ring
  rw [this]
  exact (h2.add (h1.const_mul _)).add (integrable_const _)

lemma int_pos (hμ : NonnegativeSecondMomentLaw μ) (q : ℝ) :
    Integrable (fun u : ℝ => max (u - q) 0) μ := by
  have h1 := int_id hμ
  have := hμ.1
  refine Integrable.mono' (h1.norm.add (integrable_const |q|)) (by fun_prop) ?_
  refine Filter.Eventually.of_forall (fun u => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rcases le_total (u - q) 0 with h | h
  · rw [max_eq_right h]; simp; positivity
  · rw [max_eq_left h, abs_of_nonneg h]; linarith [le_abs_self u, neg_abs_le q]

lemma int_neg (hμ : NonnegativeSecondMomentLaw μ) (q : ℝ) :
    Integrable (fun u : ℝ => max (q - u) 0) μ := by
  have h1 := int_id hμ
  have := hμ.1
  refine Integrable.mono' (h1.norm.add (integrable_const |q|)) (by fun_prop) ?_
  refine Filter.Eventually.of_forall (fun u => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rcases le_total (q - u) 0 with h | h
  · rw [max_eq_right h]; simp; positivity
  · rw [max_eq_left h, abs_of_nonneg h]; linarith [neg_abs_le u, le_abs_self q]

lemma mean_eq (hμ : NonnegativeSecondMomentLaw μ) (q : ℝ) :
    scalarMean μ = q - scalarDeficit q μ + scalarExcess q μ := by
  have := hμ.1
  unfold scalarMean scalarDeficit scalarExcess
  have : (fun u : ℝ => u) = fun u => (q - max (q-u) 0) + max (u-q) 0 := by
    ext u; rcases le_total u q with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hA : Integrable (fun u : ℝ => q - max (q-u) 0) μ := (integrable_const q).sub (int_neg hμ q)
  rw [this, integral_add hA (int_pos hμ q),
    integral_sub (integrable_const q) (int_neg hμ q)]
  simp

lemma var_eq (hμ : NonnegativeSecondMomentLaw μ) (q : ℝ) :
    scalarVariance μ = (∫ u, (u - q)^2 ∂μ) - (scalarMean μ - q)^2 := by
  have := hμ.1
  have h1 := int_id hμ
  unfold scalarVariance
  set r := scalarMean μ with hr
  have : (fun u : ℝ => (u - r)^2) = fun u => (u - q)^2 + ((-2*(r-q)) * u + (2*(r-q)*q + (r-q)^2)) := by
    ext u; ring
  have hB : Integrable (fun u : ℝ => (-2*(r-q)) * u + (2*(r-q)*q + (r-q)^2)) μ :=
    (h1.const_mul _).add (integrable_const _)
  have hC : Integrable (fun u : ℝ => (-2*(r-q)) * u) μ := h1.const_mul _
  rw [this, integral_add (int_sq_sub hμ q) hB,
    integral_add hC (integrable_const _), integral_const_mul]
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have : ∫ u, u ∂μ = r := rfl
  rw [this]; ring

lemma lower (hμ : NonnegativeSecondMomentLaw μ) (q α β γ : ℝ)
    (h : ∀ u : ℝ, 0 ≤ u → α * max (u-q) 0 + β * max (q-u) 0 + γ ≤ (u-q)^2) :
    α * scalarExcess q μ + β * scalarDeficit q μ + γ ≤ ∫ u, (u - q)^2 ∂μ := by
  have := hμ.1
  unfold scalarExcess scalarDeficit
  have hi : Integrable (fun u : ℝ => α * max (u-q) 0 + β * max (q-u) 0 + γ) μ :=
    (((int_pos hμ q).const_mul α).add ((int_neg hμ q).const_mul β)).add (integrable_const γ)
  have := integral_mono_ae hi (int_sq_sub hμ q) (hμ.2.1.mono (fun u hu => h u hu))
  have hD : Integrable (fun u : ℝ => α * max (u-q) 0 + β * max (q-u) 0) μ :=
    ((int_pos hμ q).const_mul α).add ((int_neg hμ q).const_mul β)
  have hE : Integrable (fun u : ℝ => α * max (u-q) 0) μ := (int_pos hμ q).const_mul α
  have hF : Integrable (fun u : ℝ => β * max (q-u) 0) μ := (int_neg hμ q).const_mul β
  rw [integral_add hD (integrable_const γ), integral_add hE hF,
    integral_const_mul, integral_const_mul] at this
  simpa using this

lemma deficit_bounds (hμ : NonnegativeSecondMomentLaw μ) (q : ℝ) (hq : 0 < q) :
    0 ≤ scalarDeficit q μ ∧ scalarDeficit q μ ≤ q ∧ 0 ≤ scalarExcess q μ ∧
    (scalarDeficit q μ = q → scalarExcess q μ = 0) := by
  have := hμ.1
  unfold scalarDeficit scalarExcess
  refine ⟨integral_nonneg (fun u => le_max_right _ _), ?_, integral_nonneg (fun u => le_max_right _ _), ?_⟩
  · have := integral_mono_ae (int_neg hμ q) (integrable_const q)
      (hμ.2.1.mono (fun u hu => show max (q-u) 0 ≤ q from max_le (by linarith) hq.le))
    simpa using this
  · intro hd
    -- min(u,q) = q - max(q-u,0) has integral 0
    have hmin : ∫ u, (q - max (q-u) 0) ∂μ = 0 := by
      rw [integral_sub (integrable_const q) (int_neg hμ q), hd]; simp
    have hnn : 0 ≤ᵐ[μ] fun u => q - max (q-u) 0 :=
      hμ.2.1.mono (fun u hu => show 0 ≤ q - max (q-u) 0 by
        have : max (q-u) 0 ≤ q := max_le (by linarith) hq.le
        linarith)
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn
      ((integrable_const q).sub (int_neg hμ q))).mp hmin
    have hae : ∀ᵐ u ∂μ, max (u - q) 0 = 0 := by
      filter_upwards [hz, hμ.2.1] with u hu hu0
      simp only [Pi.zero_apply] at hu
      have : max (q-u) 0 = q := by linarith
      rcases le_total (q-u) 0 with h | h
      · rw [max_eq_right h] at this; linarith
      · rw [max_eq_left h] at this
        exact max_eq_right (by linarith)
    rw [integral_congr_ae hae]; simp

end EQ48c

namespace EQ48d

lemma two_pt (w1 w2 x y : ℝ) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (hs : w1 + w2 = 1) (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    NonnegativeSecondMomentLaw (ENNReal.ofReal w1 • Measure.dirac x + ENNReal.ofReal w2 • Measure.dirac y) ∧
    ∀ f : ℝ → ℝ, ∫ u, f u ∂(ENNReal.ofReal w1 • Measure.dirac x + ENNReal.ofReal w2 • Measure.dirac y)
      = w1 * f x + w2 * f y := by
  have hI : ∀ f : ℝ → ℝ, ∫ u, f u ∂(ENNReal.ofReal w1 • Measure.dirac x + ENNReal.ofReal w2 • Measure.dirac y)
      = w1 * f x + w2 * f y := by
    intro f
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2, smul_eq_mul, smul_eq_mul]
  refine ⟨⟨⟨?_⟩, ?_, ?_⟩, hI⟩
  · simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h1 h2, hs, ENNReal.ofReal_one]
  · rw [ae_add_measure_iff]
    constructor
    · exact Measure.ae_smul_measure (by simp [hx]) _
    · exact Measure.ae_smul_measure (by simp [hy]) _
  · exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

lemma one_pt (x : ℝ) (hx : 0 ≤ x) : NonnegativeSecondMomentLaw (Measure.dirac x) := by
  refine ⟨inferInstance, by simp [hx], integrable_dirac (by simp)⟩

lemma ext_props (q r d e : ℝ) (hq : 0 < q) (hr : r = q - d + e) (hd0 : 0 ≤ d) (hdq : d ≤ q)
    (he : 0 ≤ e) (hdqe : d = q → e = 0) :
    NonnegativeSecondMomentLaw (extremalLaw q r d e) ∧
    scalarMean (extremalLaw q r d e) = r ∧
    scalarDeficit q (extremalLaw q r d e) = d ∧
    scalarExcess q (extremalLaw q r d e) = e ∧
    scalarVariance (extremalLaw q r d e) = minimumVariance q r d e := by
  unfold extremalLaw minimumVariance
  by_cases h1 : d = 0
  · simp only [if_pos h1, if_pos (Or.inl h1)]
    subst h1
    refine ⟨one_pt _ (by linarith), ?_, ?_, ?_, ?_⟩ <;>
      simp only [scalarMean, scalarDeficit, scalarExcess, scalarVariance, integral_dirac]
    · linarith
    · simp; linarith
    · simp; linarith
    · simp
  by_cases h2 : d = q
  · simp only [if_neg h1, if_pos h2, if_pos (Or.inr h2)]
    have he0 := hdqe h2
    refine ⟨one_pt _ le_rfl, ?_, ?_, ?_, ?_⟩ <;>
      simp only [scalarMean, scalarDeficit, scalarExcess, scalarVariance, integral_dirac]
    · rw [hr, h2, he0]; ring
    · rw [h2]; simp; linarith
    · rw [he0]; simp; linarith
    · simp
  have h12 : ¬ (d = 0 ∨ d = q) := by tauto
  by_cases h3 : d + e ≤ q
  · simp only [if_neg h1, if_neg h2, if_pos h3, if_neg h12]
    have hd : 0 < d := lt_of_le_of_ne hd0 (Ne.symm h1)
    have hde : 0 < d + e := by linarith
    obtain ⟨hlaw, hI⟩ := two_pt (d/(d+e)) (e/(d+e)) (q-(d+e)) (q+(d+e)) (by positivity)
      (by positivity) (by field_simp) (by linarith) (by linarith)
    have hmean : scalarMean (ENNReal.ofReal (d/(d+e)) • Measure.dirac (q-(d+e)) +
        ENNReal.ofReal (e/(d+e)) • Measure.dirac (q+(d+e))) = r := by
      simp only [scalarMean, hI]; rw [hr]; field_simp; ring
    refine ⟨hlaw, hmean, ?_, ?_, ?_⟩
    · simp only [scalarDeficit, hI]
      rw [max_eq_left (by linarith), max_eq_right (by linarith)]; field_simp; ring
    · simp only [scalarExcess, hI]
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]; field_simp; ring
    · simp only [scalarVariance, hmean, hI]; rw [hr]; field_simp; ring
  · simp only [if_neg h1, if_neg h2, if_neg h3, if_neg h12]
    have h7 : q < d + e := lt_of_not_ge h3
    have hd : 0 < d := lt_of_le_of_ne hd0 (Ne.symm h1)
    have hdq' : d < q := lt_of_le_of_ne hdq h2
    have hqd : 0 < q - d := by linarith
    have hr0 : 0 < r := by rw [hr]; linarith
    obtain ⟨hlaw, hI⟩ := two_pt (d/q) ((q-d)/q) 0 (r*q/(q-d)) (by positivity)
      (by positivity) (by field_simp; ring) le_rfl (by positivity)
    have hmean : scalarMean (ENNReal.ofReal (d/q) • Measure.dirac 0 +
        ENNReal.ofReal ((q-d)/q) • Measure.dirac (r*q/(q-d))) = r := by
      simp only [scalarMean, hI]; field_simp; ring
    have hy : q ≤ r*q/(q-d) := by
      rw [le_div_iff₀ hqd]; rw [hr]; nlinarith
    refine ⟨hlaw, hmean, ?_, ?_, ?_⟩
    · simp only [scalarDeficit, hI]
      rw [max_eq_left (by linarith), max_eq_right (by linarith)]; field_simp; ring
    · simp only [scalarExcess, hI]
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]; rw [hr]; field_simp; ring
    · simp only [scalarVariance, hmean, hI]; field_simp; ring

end EQ48d

theorem solution (q : ℝ) (hq : 0 < q) (μ : Measure ℝ)
    (hμ : NonnegativeSecondMomentLaw μ) :
    let r := scalarMean μ
    let d := scalarDeficit q μ
    let e := scalarExcess q μ
    let v := minimumVariance q r d e
    r = q-d+e ∧ 4*d*e ≤ v ∧ v ≤ scalarVariance μ ∧
    (d+e ≤ q → v = 4*d*e) ∧
    (q ≤ d+e → d < q → v = r^2*d/(q-d)) ∧
    (d = q → r = 0 ∧ e = 0 ∧ v = 0) ∧
    (d+e = q → d < q → 4*d*e = r^2*d/(q-d)) ∧
    NonnegativeSecondMomentLaw (extremalLaw q r d e) ∧
    scalarMean (extremalLaw q r d e) = r ∧
    scalarDeficit q (extremalLaw q r d e) = d ∧
    scalarExcess q (extremalLaw q r d e) = e ∧
    scalarVariance (extremalLaw q r d e) = v := by
  intro r d e v
  have hr : r = q - d + e := EQ48c.mean_eq hμ q
  obtain ⟨hd0, hdq, he, hdqe⟩ := EQ48c.deficit_bounds hμ q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := EQ48b.alg q r d e (scalarVariance μ) (∫ u, (u - q)^2 ∂μ) hq hr
    hd0 hdq he hdqe (EQ48c.var_eq hμ q) (fun α β γ h => EQ48c.lower hμ q α β γ h)
  obtain ⟨b1, b2, b3, b4, b5⟩ := EQ48d.ext_props q r d e hq hr hd0 hdq he hdqe
  exact ⟨hr, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5⟩
