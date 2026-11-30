-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.hellinger_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:30:47.728878+00:00
-- url     : https://prove2.me/submissions/c26bbdcc-ddb7-42da-bee7-a5b0702c8497

import Mathlib
import Definitions.hex_b8.hex_7a.Def_WeightedSpectralSketch_LowerBound_Stat

open MeasureTheory Set
open scoped ENNReal

namespace WeightedSpectralSketch.LowerBound.TVLShiftAux

open FoundationsRL.DECLower

/-- Hellinger distance of two measures with densities with respect to Lebesgue measure. -/
theorem hellingerSq_withDensity (a b : ℝ → ℝ) (ha0 : ∀ z, 0 ≤ a z) (hb0 : ∀ z, 0 ≤ b z)
    (ha : Measurable a) (hb : Measurable b) :
    hellingerSq (volume.withDensity fun z => ENNReal.ofReal (a z))
        (volume.withDensity fun z => ENNReal.ofReal (b z)) =
      ∫⁻ z, ENNReal.ofReal ((Real.sqrt (a z) - Real.sqrt (b z)) ^ 2) := by
  set fa : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (a z) with hfa
  set fb : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (b z) with hfb
  have mfa : Measurable fa := ENNReal.measurable_ofReal.comp ha
  have mfb : Measurable fb := ENNReal.measurable_ofReal.comp hb
  have hS : (volume.withDensity fa) + (volume.withDensity fb) = volume.withDensity (fa + fb) := (withDensity_add_left mfa fb).symm
  haveI : SigmaFinite (volume.withDensity fa) := by
    rw [hfa]; exact SigmaFinite.withDensity_ofReal a
  haveI : SigmaFinite (volume.withDensity fb) := by
    rw [hfb]; exact SigmaFinite.withDensity_ofReal b
  have hacμ : (volume.withDensity fa) ≪ (volume.withDensity fa) + (volume.withDensity fb) := Measure.AbsolutelyContinuous.rfl.add_right (volume.withDensity fb)
  have hacν : (volume.withDensity fb) ≪ (volume.withDensity fa) + (volume.withDensity fb) := by
    rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right (volume.withDensity fa)
  have h1 := Measure.rnDeriv_mul_rnDeriv (κ := volume) hacμ
  have h2 := Measure.rnDeriv_mul_rnDeriv (κ := volume) hacν
  have hμd : (volume.withDensity fa).rnDeriv volume =ᵐ[volume] fa := Measure.rnDeriv_withDensity _ mfa
  have hνd : (volume.withDensity fb).rnDeriv volume =ᵐ[volume] fb := Measure.rnDeriv_withDensity _ mfb
  have hSd : ((volume.withDensity fa) + (volume.withDensity fb)).rnDeriv volume =ᵐ[volume] fa + fb := by
    rw [hS]; exact Measure.rnDeriv_withDensity _ (mfa.add mfb)
  unfold hellingerSq
  conv_lhs => rw [hS]
  rw [lintegral_withDensity_eq_lintegral_mul _ (mfa.add mfb) (by
    apply Measurable.ennreal_ofReal
    apply Measurable.pow_const
    apply Measurable.sub
    · exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt
    · exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt)]
  rw [← hS]
  apply lintegral_congr_ae
  filter_upwards [h1, h2, hμd, hνd, hSd] with z e1 e2 e3 e4 e5
  simp only [Pi.mul_apply, Pi.add_apply] at e1 e2 e3 e4 e5 ⊢
  rw [e3, e5] at e1
  rw [e4, e5] at e2
  -- e1 : r * (fa z + fb z) = fa z, e2 : s * (fa z + fb z) = fb z
  set r := (volume.withDensity fa).rnDeriv ((volume.withDensity fa) + (volume.withDensity fb)) z
  set s := (volume.withDensity fb).rnDeriv ((volume.withDensity fa) + (volume.withDensity fb)) z
  have hfa' : fa z = ENNReal.ofReal (a z) := rfl
  have hfb' : fb z = ENNReal.ofReal (b z) := rfl
  by_cases hc : a z + b z = 0
  · have haz : a z = 0 := by linarith [ha0 z, hb0 z]
    have hbz : b z = 0 := by linarith [ha0 z, hb0 z]
    simp [hfa', hfb', haz, hbz]
  · have hcpos : 0 < a z + b z := lt_of_le_of_ne (by linarith [ha0 z, hb0 z]) (Ne.symm hc)
    have hsum : fa z + fb z = ENNReal.ofReal (a z + b z) := by
      rw [hfa', hfb', ENNReal.ofReal_add (ha0 z) (hb0 z)]
    rw [hsum] at e1 e2 ⊢
    have hr : r ≠ ⊤ := by
      intro h; rw [h, ENNReal.top_mul (by simpa using hcpos)] at e1
      rw [hfa'] at e1; exact ENNReal.ofReal_ne_top e1.symm
    have hs : s ≠ ⊤ := by
      intro h; rw [h, ENNReal.top_mul (by simpa using hcpos)] at e2
      rw [hfb'] at e2; exact ENNReal.ofReal_ne_top e2.symm
    have er : ENNReal.toReal r * (a z + b z) = a z := by
      have := congrArg ENNReal.toReal e1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcpos.le, hfa',
        ENNReal.toReal_ofReal (ha0 z)] at this
    have es : ENNReal.toReal s * (a z + b z) = b z := by
      have := congrArg ENNReal.toReal e2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcpos.le, hfb',
        ENNReal.toReal_ofReal (hb0 z)] at this
    have er' : ENNReal.toReal r = a z / (a z + b z) := by field_simp; linarith
    have es' : ENNReal.toReal s = b z / (a z + b z) := by field_simp; linarith
    rw [er', es', ← ENNReal.ofReal_mul (by positivity), Real.sqrt_div (ha0 z),
      Real.sqrt_div (hb0 z)]
    congr 1
    have hsq : Real.sqrt (a z + b z) ^ 2 = a z + b z := Real.sq_sqrt hcpos.le
    have hpos : 0 < Real.sqrt (a z + b z) := Real.sqrt_pos.2 hcpos
    field_simp
    rw [hsq]

/-- Translation of a measure with density. -/
theorem map_withDensity_add (p : ℝ → ℝ) (hp : Measurable p) (h : ℝ) :
    (volume.withDensity fun z => ENNReal.ofReal (p z)).map (fun z => z + h) =
      volume.withDensity fun z => ENNReal.ofReal (p (z - h)) := by
  ext s hs
  rw [Measure.map_apply (measurable_add_const h) hs, withDensity_apply _ (measurable_add_const h hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_add_const h hs),
    ← lintegral_indicator hs]
  rw [← lintegral_add_right_eq_self (μ := volume)
    (fun y => s.indicator (fun z => ENNReal.ofReal (p (z - h))) y) h]
  apply lintegral_congr
  intro z
  by_cases hz : z + h ∈ s
  · rw [Set.indicator_of_mem (show z ∈ (fun z => z + h) ⁻¹' s from hz),
      Set.indicator_of_mem hz]
    simp
  · rw [Set.indicator_of_notMem (show z ∉ (fun z => z + h) ⁻¹' s from hz),
      Set.indicator_of_notMem hz]

/-- Cauchy–Schwarz on a set: `(∫⁻ f)² ≤ μ(I) ∫⁻ f²`. -/
theorem sq_setLIntegral_le (I : Set ℝ) (f : ℝ → ℝ≥0∞) (hf : AEMeasurable f (volume.restrict I)) :
    (∫⁻ s in I, f s) ^ 2 ≤ volume I * ∫⁻ s in I, f s ^ 2 := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict I) hpq hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply,
    MeasurableSet.univ, univ_inter, one_mul] at this
  have h2 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    intro x
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hrp : ∀ y : ℝ → ℝ≥0∞, (fun s => y s ^ (2 : ℝ)) = fun s => y s ^ 2 := by
    intro y; funext s; rw [← ENNReal.rpow_natCast]; norm_num
  rw [hrp] at this
  calc (∫⁻ s in I, f s) ^ 2
      ≤ ((∫⁻ s in I, f s ^ 2) ^ (1 / 2 : ℝ) * volume I ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = volume I * ∫⁻ s in I, f s ^ 2 := by
        rw [mul_pow, h2, h2, mul_comm]

theorem shift_core (u : ℝ → ℝ) (hAC : ∀ a b : ℝ, AbsolutelyContinuousOnInterval u a b) (h : ℝ)
    (hh : 0 ≤ h) :
    ∫⁻ z, ENNReal.ofReal ((u z - u (z - h)) ^ 2) ≤
      ENNReal.ofReal (h ^ 2) * ∫⁻ z, ENNReal.ofReal (deriv u z ^ 2) := by
  set G : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (deriv u s ^ 2) with hG
  have mG : Measurable G := ENNReal.measurable_ofReal.comp ((measurable_deriv u).pow_const 2)
  -- pointwise bound
  have hpt : ∀ z, ENNReal.ofReal ((u z - u (z - h)) ^ 2) ≤
      ENNReal.ofReal h * ∫⁻ s in Ioc (z - h) z, G s := by
    intro z
    have hftc := (hAC (z - h) z).integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le (by linarith)] at hftc
    have e1 : ENNReal.ofReal ((u z - u (z - h)) ^ 2) = ‖u z - u (z - h)‖ₑ ^ 2 := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [e1, ← hftc]
    calc ‖∫ s in Ioc (z - h) z, deriv u s‖ₑ ^ 2
        ≤ (∫⁻ s in Ioc (z - h) z, ‖deriv u s‖ₑ) ^ 2 := by
          gcongr; exact enorm_integral_le_lintegral_enorm _
      _ ≤ volume (Ioc (z - h) z) * ∫⁻ s in Ioc (z - h) z, ‖deriv u s‖ₑ ^ 2 :=
          sq_setLIntegral_le _ _ (measurable_deriv u).enorm.aemeasurable
      _ = ENNReal.ofReal h * ∫⁻ s in Ioc (z - h) z, G s := by
          rw [Real.volume_Ioc, show z - (z - h) = h by ring]
          congr 1
          apply lintegral_congr
          intro s
          rw [hG, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  calc ∫⁻ z, ENNReal.ofReal ((u z - u (z - h)) ^ 2)
      ≤ ∫⁻ z, ENNReal.ofReal h * ∫⁻ s in Ioc (z - h) z, G s := lintegral_mono hpt
    _ = ENNReal.ofReal h * ∫⁻ z, ∫⁻ s, Set.indicator {p : ℝ × ℝ | p.1 - h < p.2 ∧ p.2 ≤ p.1}
          (fun p => G p.2) (z, s) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        apply lintegral_congr
        intro z
        rw [← lintegral_indicator measurableSet_Ioc]
        apply lintegral_congr
        intro s
        by_cases hs : s ∈ Ioc (z - h) z
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (z, s) ∈ {p : ℝ × ℝ |
            p.1 - h < p.2 ∧ p.2 ≤ p.1} from hs)]
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (z, s) ∉ {p : ℝ × ℝ |
            p.1 - h < p.2 ∧ p.2 ≤ p.1} from hs)]
    _ = ENNReal.ofReal h * ∫⁻ s, ∫⁻ z, Set.indicator {p : ℝ × ℝ | p.1 - h < p.2 ∧ p.2 ≤ p.1}
          (fun p => G p.2) (z, s) := by
        congr 1
        apply lintegral_lintegral_swap
        apply Measurable.aemeasurable
        apply Measurable.indicator (mG.comp measurable_snd)
        apply MeasurableSet.inter
        · exact measurableSet_lt (measurable_fst.sub_const h) measurable_snd
        · exact measurableSet_le measurable_snd measurable_fst
    _ = ENNReal.ofReal h * ∫⁻ s, ENNReal.ofReal h * G s := by
        congr 1
        apply lintegral_congr
        intro s
        have : (fun z => Set.indicator {p : ℝ × ℝ | p.1 - h < p.2 ∧ p.2 ≤ p.1}
            (fun p => G p.2) (z, s)) = Set.indicator (Ico s (s + h)) (fun _ => G s) := by
          funext z
          by_cases hz : z ∈ Ico s (s + h)
          · rw [Set.indicator_of_mem hz, Set.indicator_of_mem]
            simp only [mem_setOf_eq]; constructor <;> linarith [hz.1, hz.2]
          · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem]
            simp only [mem_setOf_eq, not_and, not_le]
            intro h1
            simp only [mem_Ico, not_and, not_lt] at hz
            by_contra hc
            push Not at hc
            have := hz hc
            linarith
        rw [this, lintegral_indicator_const measurableSet_Ico, Real.volume_Ico,
          show s + h - s = h by ring, mul_comm]
    _ = ENNReal.ofReal (h ^ 2) * ∫⁻ z, G z := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul hh, sq]

end WeightedSpectralSketch.LowerBound.TVLShiftAux

open WeightedSpectralSketch.LowerBound WeightedSpectralSketch.LowerBound.TVLShiftAux in
theorem solution (p : ℝ → ℝ) (hp_nonneg : ∀ z, 0 ≤ p z) (hp_meas : Measurable p)
    (hp_one : ∫⁻ z, ENNReal.ofReal (p z) = 1)
    (hAC : ∀ a b : ℝ, AbsolutelyContinuousOnInterval (fun z => Real.sqrt (p z)) a b)
    (hfin : ∫⁻ z, ENNReal.ofReal (deriv (fun z => Real.sqrt (p z)) z ^ 2) < ⊤) (h : ℝ) :
    hellinger2 (volume.withDensity fun z => ENNReal.ofReal (p z))
        ((volume.withDensity fun z => ENNReal.ofReal (p z)).map fun z => z + h) ≤
      ENNReal.ofReal (h ^ 2 / 2) *
        ∫⁻ z, ENNReal.ofReal (deriv (fun z => Real.sqrt (p z)) z ^ 2) := by
  set u : ℝ → ℝ := fun z => Real.sqrt (p z) with hu
  rw [map_withDensity_add p hp_meas h]
  unfold hellinger2
  rw [hellingerSq_withDensity p (fun z => p (z - h)) hp_nonneg (fun z => hp_nonneg _) hp_meas
    (hp_meas.comp (measurable_sub_const h))]
  have key : ∫⁻ z, ENNReal.ofReal ((Real.sqrt (p z) - Real.sqrt (p (z - h))) ^ 2) ≤
      ENNReal.ofReal (h ^ 2) * ∫⁻ z, ENNReal.ofReal (deriv u z ^ 2) := by
    rcases le_total 0 h with hh | hh
    · exact shift_core u hAC h hh
    · have := shift_core u hAC (-h) (by linarith)
      rw [← lintegral_add_right_eq_self (μ := volume)
        (fun z => ENNReal.ofReal ((Real.sqrt (p z) - Real.sqrt (p (z - h))) ^ 2)) h]
      simp only [add_sub_cancel_right, neg_sq] at this ⊢
      refine le_trans (le_of_eq ?_) this
      apply lintegral_congr
      intro z
      simp only [hu, sub_neg_eq_add]
      congr 1
      ring
  calc (∫⁻ z, ENNReal.ofReal ((Real.sqrt (p z) - Real.sqrt (p (z - h))) ^ 2)) / 2
      ≤ ENNReal.ofReal (h ^ 2) * (∫⁻ z, ENNReal.ofReal (deriv u z ^ 2)) / 2 := by gcongr
    _ = ENNReal.ofReal (h ^ 2 / 2) * ∫⁻ z, ENNReal.ofReal (deriv u z ^ 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul,
          ENNReal.div_eq_inv_mul]
        ring
