-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P28.tv_upper_information
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:06:28.856223+00:00
-- url     : https://prove2.me/submissions/b97b0551-4e1c-4385-8cee-2e07833ae96e

import Definitions.hex_a2.hex_65.Def_QAlgorithms_Papers_Independent_Intakenext100_P28
import Mathlib.Tactic

noncomputable section

open MeasureTheory Set Filter

open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory

namespace QAlgorithms.Papers.Independent.Intakenext100.P28

universe u

attribute [local instance] Classical.propDecidable

theorem aux_scalar (x : ℝ) (hx : 0 ≤ x) : 3 * (x-1)^2 ≤ (2*x+4) * (x * Real.log x - x + 1) := by
  set g : ℝ → ℝ := fun x => (2*x+4) * (x * Real.log x - x + 1) - 3 * (x-1)^2 with hg
  set g' : ℝ → ℝ := fun x => 4 * x * Real.log x + 4 * Real.log x - 8*x + 8 with hg'
  have hc : Continuous g := by
    have : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
    fun_prop
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt g (g' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun x => x * Real.log x - x + 1) (Real.log x) x := by
      have := ((Real.hasDerivAt_mul_log hx.ne').sub (hasDerivAt_id x)).add_const 1
      simpa using this
    have h2 : HasDerivAt (fun x : ℝ => 2*x+4) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).add_const 4
    have h3 : HasDerivAt (fun x : ℝ => 3*(x-1)^2) (6*(x-1)) x := by
      have := (((hasDerivAt_id x).sub_const 1).pow 2).const_mul 3
      refine this.congr_deriv ?_
      simp; ring
    refine ((h2.mul h1).sub h3).congr_deriv ?_
    simp only [hg']; ring
  have hd2 : ∀ x : ℝ, 0 < x → HasDerivAt g' (4 * (Real.log x + 1/x - 1)) x := by
    intro x hx
    have h1 : HasDerivAt (fun x => 4 * (x * Real.log x) + 4 * Real.log x - 8*x + 8)
        (4 * (Real.log x + 1) + 4 * x⁻¹ - 8) x := by
      have := ((((Real.hasDerivAt_mul_log hx.ne').const_mul 4).add ((Real.hasDerivAt_log hx.ne').const_mul 4)).sub ((hasDerivAt_id x).const_mul 8)).add_const 8
      refine this.congr_deriv ?_
      simp
    have e : g' = fun x => 4 * (x * Real.log x) + 4 * Real.log x - 8*x + 8 := by
      funext y; simp only [hg']; ring
    rw [e]; refine h1.congr_deriv ?_
    rw [one_div]; ring
  have hmono : MonotoneOn g' (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun x hx => (hd2 x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; exact fun x hx => (hd2 x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; intro x hx
      rw [(hd2 x hx).deriv]
      have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < x from hx)
      rw [one_div]; linarith
  have g'1 : g' 1 = 0 := by simp [hg']
  have g1 : g 1 = 0 := by simp [hg]
  have : 0 ≤ g x := by
    rcases le_total 1 x with h | h
    · have : MonotoneOn g (Set.Ici 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 1) hc.continuousOn
        · rw [interior_Ici]; exact fun y hy => (hd y (lt_trans one_pos hy)).differentiableAt.differentiableWithinAt
        · rw [interior_Ici]; intro y hy
          have hy1 : (1:ℝ) < y := hy
          rw [(hd y (by linarith)).deriv, ← g'1]
          exact hmono (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr (by linarith)) hy1.le
      have := this (Set.self_mem_Ici) h h
      linarith
    · have : AntitoneOn g (Set.Icc 0 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hc.continuousOn
        · rw [interior_Icc]; exact fun y hy => (hd y hy.1).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro y hy
          rw [(hd y hy.1).deriv, ← g'1]
          exact hmono (Set.mem_Ioi.mpr hy.1) (Set.mem_Ioi.mpr one_pos) hy.2.le
      have := this ⟨hx, h⟩ ⟨by norm_num, le_refl _⟩ h
      linarith
  simp only [hg] at this; linarith

theorem aux_tv {A : Type*} [MeasurableSpace A] (P Q : Measure A) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    fullVariation P Q = ∫⁻ x, ENNReal.ofReal |(P.rnDeriv Q x).toReal - 1| ∂Q := by
  have hQμ : Q ≪ P + Q := by
    rw [add_comm]; exact Measure.AbsolutelyContinuous.add_right (Measure.AbsolutelyContinuous.refl Q) P
  unfold fullVariation rnDensityReal
  rw [← lintegral_rnDeriv_mul hQμ (Measurable.aemeasurable (by fun_prop))]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := P + Q) hPQ, Measure.rnDeriv_lt_top Q (P+Q)] with x hx hq
  rw [← hx, Pi.mul_apply, ENNReal.toReal_mul]
  conv_rhs => rw [← ENNReal.ofReal_toReal hq.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  congr 1
  have h0 : 0 ≤ (Q.rnDeriv (P+Q) x).toReal := ENNReal.toReal_nonneg
  conv_rhs => rw [← abs_of_nonneg h0, ← abs_mul]
  congr 1; ring

theorem aux_int {A : Type*} [MeasurableSpace A] (P Q : Measure A) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    Integrable (fun x => (P.rnDeriv Q x).toReal) Q ∧ ∫ x, (P.rnDeriv Q x).toReal ∂Q = 1 := by
  refine ⟨Measure.integrable_toReal_rnDeriv, ?_⟩
  rw [Measure.integral_toReal_rnDeriv hPQ]; simp

theorem aux_mpinsker {A : Type*} [MeasurableSpace A] (P Q : Measure A) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    fullVariation P Q ^ 2 ≤ 2 * InformationTheory.klDiv P Q := by
  by_cases hfin : InformationTheory.klDiv P Q = ∞
  · rw [hfin, ENNReal.mul_top (by norm_num)]; exact le_top
  obtain ⟨hPQ, hint⟩ := InformationTheory.klDiv_ne_top_iff.mp hfin
  have hk : Integrable (fun x => InformationTheory.klFun (P.rnDeriv Q x).toReal) Q :=
    (InformationTheory.integrable_klFun_rnDeriv_iff hPQ).mpr hint
  obtain ⟨hri, hr1⟩ := aux_int P Q hPQ
  have hkd : InformationTheory.klDiv P Q
      = ENNReal.ofReal (∫ x, InformationTheory.klFun (P.rnDeriv Q x).toReal ∂Q) := by
    rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hPQ]
    exact (ofReal_integral_eq_lintegral_ofReal hk
      (Filter.Eventually.of_forall fun x => InformationTheory.klFun_nonneg ENNReal.toReal_nonneg)).symm
  set r : A → ℝ := fun x => (P.rnDeriv Q x).toReal with hr
  have hdi : Integrable (fun x => |r x - 1|) Q := (hri.sub (integrable_const 1)).abs
  set V := ∫ x, |r x - 1| ∂Q with hV
  set K := ∫ x, InformationTheory.klFun (r x) ∂Q with hK
  have hV0 : 0 ≤ V := integral_nonneg fun _ => abs_nonneg _
  have hK0 : 0 ≤ K := integral_nonneg fun x => InformationTheory.klFun_nonneg ENNReal.toReal_nonneg
  have key : ∀ t : ℝ, 0 < t → V ≤ (2 * t + K / t)/2 := by
    intro t ht
    have pt : ∀ x, |r x - 1| ≤ (t * ((2 * r x + 4)/3) + InformationTheory.klFun (r x) / t)/2 := by
      intro x
      have h0 : 0 ≤ r x := ENNReal.toReal_nonneg
      set w := (2 * r x + 4)/3 with hw
      have w0 : 0 < w := by rw [hw]; linarith
      have h1 : (r x - 1)^2 ≤ w * InformationTheory.klFun (r x) := by
        have := aux_scalar (r x) h0
        have e : InformationTheory.klFun (r x) = r x * Real.log (r x) - r x + 1 := by
          unfold InformationTheory.klFun; ring
        rw [e, hw]; linarith
      have k0 := InformationTheory.klFun_nonneg h0
      have h2 : |r x - 1|^2 ≤ (t * w) * (InformationTheory.klFun (r x) / t) := by
        rw [sq_abs]; refine h1.trans (le_of_eq ?_); field_simp
      have a0 : 0 ≤ t * w := by positivity
      have b0 : 0 ≤ InformationTheory.klFun (r x) / t := div_nonneg k0 ht.le
      nlinarith [sq_nonneg (t*w - InformationTheory.klFun (r x) / t), abs_nonneg (r x - 1)]
    have i1 : Integrable (fun x => t * ((2 * r x + 4)/3)) Q :=
      (((hri.const_mul 2).add (integrable_const 4)).div_const 3).const_mul t
    have i2 : Integrable (fun x => InformationTheory.klFun (r x) / t) Q := hk.div_const t
    have := integral_mono hdi ((i1.add i2).div_const 2) pt
    have j : ∫ x, (2 * r x + 4)/3 ∂Q = 2 := by
      rw [integral_div, integral_add (hri.const_mul 2) (integrable_const 4), integral_const_mul, hr1]
      simp; norm_num
    rw [integral_div] at j
    rw [integral_div, integral_add' i1 i2, integral_const_mul, integral_div, j] at this
    rw [integral_div] at this
    rw [mul_comm 2 t]; exact this
  have main : V^2 ≤ 2 * K := by
    rcases eq_or_lt_of_le hK0 with h | h
    · have : V ≤ 0 := by
        by_contra hc
        push Not at hc
        have := key (V/2) (by linarith)
        rw [← h] at this; simp at this; linarith
      have : V = 0 := le_antisymm this hV0
      rw [this, ← h]; norm_num
    · set s := Real.sqrt (K/2) with hs
      have s0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
      have s2 : s^2 = K/2 := Real.sq_sqrt (by linarith)
      have := key s s0
      have e : (2 * s + K / s)/2 = 2 * s := by
        have : K = 2 * s^2 := by linarith
        rw [this]; field_simp; ring
      rw [e] at this
      have := pow_le_pow_left₀ hV0 this 2
      linarith [show (2*s)^2 = 4 * s^2 by ring]
  have eV : fullVariation P Q = ENNReal.ofReal V := by
    rw [aux_tv P Q hPQ]
    exact (ofReal_integral_eq_lintegral_ofReal hdi (Filter.Eventually.of_forall fun x => abs_nonneg _)).symm
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [eV, hkd, ← ENNReal.ofReal_pow hV0, h2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal main

/-- Theorem 17: TV log e<=D+E_P|relative information|. Sason--Verdu, arXiv:1508.00335v7, PDF p.37.  -/
theorem _root_.solution
    (b : LogBase) {A : Type u} [MeasurableSpace A] (P Q : Measure A)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    fullVariation P Q * ENNReal.ofReal (logBaseE b) ≤ kl b P Q + absInfo b P Q  := by
  have hlb : 0 < Real.log b.val := Real.log_pos b.one_lt
  have e0 : 0 < logBaseE b := by unfold logBaseE; positivity
  by_cases hfin : InformationTheory.klDiv P Q = ∞
  · have : kl b P Q = ∞ := by
      unfold kl; rw [hfin, ENNReal.mul_top]; simpa using e0
    rw [this, top_add]; exact le_top
  obtain ⟨_, hint⟩ := InformationTheory.klDiv_ne_top_iff.mp hfin
  obtain ⟨hri, hr1⟩ := aux_int P Q hPQ
  set r : A → ℝ := fun x => (P.rnDeriv Q x).toReal with hr
  have hpos : ∀ᵐ x ∂P, 0 < r x ∧ llr P Q x = Real.log (r x) := by
    filter_upwards [Measure.rnDeriv_pos hPQ, hPQ.ae_le (Measure.rnDeriv_lt_top P Q)] with x h1 h2
    exact ⟨ENNReal.toReal_pos h1.ne' h2.ne, rfl⟩
  have hD : kl b P Q = ENNReal.ofReal (logBaseE b * ∫ x, llr P Q x ∂P) := by
    unfold kl
    rw [InformationTheory.klDiv_of_ac_of_integrable hPQ hint, ENNReal.ofReal_mul e0.le]
    simp
  have hD0 : 0 ≤ ∫ x, llr P Q x ∂P := by
    have := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hPQ hint
    simpa using this
  have hrel : ∀ᵐ x ∂P, relativeInfo b P Q x = ((logBaseE b * llr P Q x : ℝ) : EReal) := by
    filter_upwards [hpos, hPQ.ae_le (Measure.rnDeriv_lt_top P Q)] with x hx h2
    unfold relativeInfo elogB
    have : P.rnDeriv Q x = ENNReal.ofReal (r x) := (ENNReal.ofReal_toReal h2.ne).symm
    rw [this, ENNReal.log_ofReal_of_pos hx.1, ← EReal.coe_mul, hx.2, mul_comm]
  set f : A → ℝ := fun x => llr P Q x with hf
  have hfp : Integrable (fun x => max (f x) 0) P := hint.pos_part
  have hfm : Integrable (fun x => max (-f x) 0) P := hint.neg_part
  -- the negative part is at most half the variation
  have hdi : Integrable (fun x => |r x - 1|) Q := (hri.sub (integrable_const 1)).abs
  set V := ∫ x, |r x - 1| ∂Q with hV
  have hV0 : 0 ≤ V := integral_nonneg fun _ => abs_nonneg _
  have eV : fullVariation P Q = ENNReal.ofReal V := by
    rw [aux_tv P Q hPQ]
    exact (ofReal_integral_eq_lintegral_ofReal hdi (Filter.Eventually.of_forall fun x => abs_nonneg _)).symm
  have hneg : 2 * ∫ x, max (-f x) 0 ∂P ≤ V := by
    have h1 : ∫ x, max (-f x) 0 ∂P = ∫ x, r x * max (-f x) 0 ∂Q := by
      rw [← integral_rnDeriv_smul hPQ]; rfl
    have i1 : Integrable (fun x => r x * max (-f x) 0) Q := by
      have := (integrable_rnDeriv_smul_iff hPQ).mpr hfm
      exact this
    have h2 : ∫ x, r x * max (-f x) 0 ∂Q ≤ ∫ x, (|r x - 1| - (r x - 1))/2 ∂Q := by
      refine integral_mono i1 ((hdi.sub (hri.sub (integrable_const 1))).div_const 2) fun x => ?_
      have h0 : 0 ≤ r x := ENNReal.toReal_nonneg
      have e2 : (|r x - 1| - (r x - 1))/2 = max (1 - r x) 0 := by
        rcases le_total (r x) 1 with h | h
        · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
        · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
      rw [e2]
      have ef : f x = Real.log (r x) := by
        show Real.log (P.rnDeriv Q x).toReal = _; rfl
      rw [ef]
      rcases eq_or_lt_of_le h0 with h | h
      · rw [← h]; simp
      rw [mul_max_of_nonneg _ _ h0, mul_zero]
      apply max_le_max _ le_rfl
      have := Real.one_sub_inv_le_log_of_pos h
      have := mul_le_mul_of_nonneg_left this h0
      rw [mul_sub, mul_inv_cancel₀ h.ne'] at this
      linarith
    have h3 : ∫ x, (|r x - 1| - (r x - 1))/2 ∂Q = V/2 := by
      rw [integral_div, integral_sub hdi (f := fun x => |r x - 1|) (g := fun x => r x - 1) (hri.sub (integrable_const 1)),
        integral_sub hri (integrable_const 1), hr1]
      simp [hV]
    linarith
  have habsI : Integrable (fun x => |f x|) P := hint.abs
  have habs : ∫ x, |f x| ∂P = ∫ x, f x ∂P + 2 * ∫ x, max (-f x) 0 ∂P := by
    rw [← integral_const_mul, ← integral_add hint (hfm.const_mul 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show |f x| = f x + 2 * max (-f x) 0
    rcases le_total (f x) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
  have hAbsInfo : absInfo b P Q = ENNReal.ofReal (logBaseE b * ∫ x, |f x| ∂P) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (habsI.const_mul _)
      (Filter.Eventually.of_forall fun x => mul_nonneg e0.le (abs_nonneg _))]
    refine lintegral_congr_ae ?_
    filter_upwards [hrel] with x hx
    rw [hx, ← EReal.coe_neg, ← EReal.coe_strictMono.monotone.map_max, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    congr 1
    show max (logBaseE b * f x) (-(logBaseE b * f x)) = logBaseE b * |f x|
    rw [← abs_of_nonneg e0.le, ← abs_mul, abs_of_nonneg e0.le]
    rfl
  have hNegInfo : negativeInfo b P Q = ENNReal.ofReal (logBaseE b * ∫ x, max (-f x) 0 ∂P) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hfm.const_mul _)
      (Filter.Eventually.of_forall fun x => mul_nonneg e0.le (le_max_right _ _))]
    refine lintegral_congr_ae ?_
    filter_upwards [hrel] with x hx
    rw [hx, ← EReal.coe_neg, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    rw [mul_max_of_nonneg _ _ e0.le, mul_zero, mul_neg]
    change ENNReal.ofReal _ = _
    simp [ENNReal.ofReal_max, hf]
  have hm0 : 0 ≤ ∫ x, max (-f x) 0 ∂P := integral_nonneg fun _ => le_max_right _ _
  have ha0 : 0 ≤ ∫ x, |f x| ∂P := integral_nonneg fun _ => abs_nonneg _
  rw [hAbsInfo, eV, hD, ← ENNReal.ofReal_mul hV0, ← ENNReal.ofReal_add (mul_nonneg e0.le hD0) (mul_nonneg e0.le ha0)]
  apply ENNReal.ofReal_le_ofReal
  have hpart : V ≤ ∫ x, f x ∂P + ∫ x, |f x| ∂P := by
    have h1 : ∫ x, max (f x) 0 ∂P = ∫ x, r x * max (f x) 0 ∂Q := by
      rw [← integral_rnDeriv_smul hPQ]; rfl
    have i1 : Integrable (fun x => r x * max (f x) 0) Q := (integrable_rnDeriv_smul_iff hPQ).mpr hfp
    have h2 : ∫ x, (|r x - 1| + (r x - 1))/2 ∂Q ≤ ∫ x, r x * max (f x) 0 ∂Q := by
      refine integral_mono ((hdi.add (hri.sub (integrable_const 1))).div_const 2) i1 fun x => ?_
      have h0 : 0 ≤ r x := ENNReal.toReal_nonneg
      have e2 : (|r x - 1| + (r x - 1))/2 = max (r x - 1) 0 := by
        rcases le_total (r x) 1 with h | h
        · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
        · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
      rw [e2]
      have ef : f x = Real.log (r x) := rfl
      rw [ef]
      rcases eq_or_lt_of_le h0 with h | h
      · rw [← h]; simp
      rw [mul_max_of_nonneg _ _ h0, mul_zero]
      apply max_le_max _ le_rfl
      have := Real.one_sub_inv_le_log_of_pos h
      have := mul_le_mul_of_nonneg_left this h0
      rw [mul_sub, mul_inv_cancel₀ h.ne'] at this
      linarith
    have h3 : ∫ x, (|r x - 1| + (r x - 1))/2 ∂Q = V/2 := by
      rw [integral_div, integral_add hdi (f := fun x => |r x - 1|) (g := fun x => r x - 1) (hri.sub (integrable_const 1)),
        integral_sub hri (integrable_const 1), hr1]
      simp [hV]
    have h4 : 2 * ∫ x, max (f x) 0 ∂P = ∫ x, f x ∂P + ∫ x, |f x| ∂P := by
      rw [← integral_const_mul, ← integral_add hint habsI]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      show 2 * max (f x) 0 = f x + |f x|
      rcases le_total (f x) 0 with h | h
      · rw [abs_of_nonpos h, max_eq_right h]; ring
      · rw [abs_of_nonneg h, max_eq_left h]; ring
    linarith
  have := mul_le_mul_of_nonneg_left hpart e0.le
  nlinarith


end QAlgorithms.Papers.Independent.Intakenext100.P28

end

