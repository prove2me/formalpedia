-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.two_discount_payoffs_real_from_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:42:10.905635+00:00
-- url     : https://prove2.me/submissions/5dbbbfc2-f268-4bab-99ff-a8eb5dc02521

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

/-- The actual two-discount and overshoot payoffs are measurable and
    bounded when their clocks have the correct order. An equality of
    their nonnegative integrals is therefore an equality of real means. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hJ : Measurable (fun a : ℝ≥0 × Ω => X a.1 a.2))
    (p u x c : ℝ) (hp : 0 ≤ p) (hu : 0 ≤ u) (hc : 0 ≤ c) :
    let τ := tauMinus X (-x)
    let T := hitNegative X x
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    let L := hitTwoTimePayoff X p u x
    let R := downEsscherPayoff X p c x
    Measurable τ → Measurable T →
    (∀ᵐ w ∂P, τ w ≠ ⊤ → τ w ≤ T w) →
    (∀ w, τ w ≠ ⊤ → X (r w) w ≤ -x) →
    (∫⁻ w, ENNReal.ofReal (L w) ∂P) = (∫⁻ w, ENNReal.ofReal (R w) ∂P) →
    Measurable L ∧ Measurable R ∧ (∫ w, L w ∂P) = ∫ w, R w ∂P := by
  classical
  intro τ T r L R hτ hT hOrder hDef hEq
  let t : Ω → ℝ≥0 := fun w => (T w).untopD 0
  have hr : Measurable r := hτ.untopD 0
  have ht : Measurable t := hT.untopD 0
  have hV : Measurable (fun w => X (r w) w) := hJ.comp (hr.prodMk measurable_id)
  have hLrep (w : Ω) : L w = if T w = ⊤ ∨ τ w = ⊤ then 0 else
      Real.exp (-p*(t w : ℝ)-u*((t w : ℝ)-(r w : ℝ))) := by
    by_cases h : T w = ⊤ ∨ τ w = ⊤
    · rw [if_pos h]
      change (match T w with
        | ⊤ => (0 : ℝ)
        | (a : ℝ≥0) => match τ w with
          | ⊤ => 0
          | (b : ℝ≥0) => Real.exp (-p*(a : ℝ)-u*((a : ℝ)-(b : ℝ)))) = _
      rcases h with h | h
      · rw [h]
      · rw [h]
        cases T w <;> rfl
    · rw [if_neg h]
      obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp (fun hc => h (Or.inl hc))
      obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp (fun hc => h (Or.inr hc))
      change (match T w with
        | ⊤ => (0 : ℝ)
        | (a : ℝ≥0) => match τ w with
          | ⊤ => 0
          | (b : ℝ≥0) => Real.exp (-p*(a : ℝ)-u*((a : ℝ)-(b : ℝ)))) = _
      dsimp only [t,r]
      rw [← ha, ← hb, WithTop.untopD_coe, WithTop.untopD_coe]
  have hRrep (w : Ω) : R w = if τ w = ⊤ then 0 else
      Real.exp (-p*(r w : ℝ) + c*(X (r w) w+x)) := by
    change (match τ w with
      | ⊤ => (0 : ℝ)
      | (a : ℝ≥0) => Real.exp (-p*(a : ℝ)+c*(X a w+x))) = _
    by_cases h : τ w = ⊤
    · rw [if_pos h,h]
    · rw [if_neg h]
      obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp h
      dsimp only [r]
      rw [← ha, WithTop.untopD_coe]
  have hLm : Measurable L := by
    rw [show L = _ from funext hLrep]
    apply Measurable.ite ((hT (measurableSet_singleton ⊤)).union (hτ (measurableSet_singleton ⊤))) measurable_const
    exact Real.measurable_exp.comp ((measurable_const.mul (measurable_coe_nnreal_real.comp ht)).sub
      (measurable_const.mul ((measurable_coe_nnreal_real.comp ht).sub (measurable_coe_nnreal_real.comp hr))))
  have hRm : Measurable R := by
    rw [show R = _ from funext hRrep]
    exact Measurable.ite (hτ (measurableSet_singleton ⊤)) measurable_const
      (Real.measurable_exp.comp ((measurable_const.mul (measurable_coe_nnreal_real.comp hr)).add
        (measurable_const.mul (hV.add_const x))))
  have hLB : ∀ᵐ w ∂P, 0 ≤ L w ∧ L w ≤ 1 := by
    filter_upwards [hOrder] with w hw
    rw [hLrep]
    by_cases hj : T w = ⊤ ∨ τ w = ⊤
    · rw [if_pos hj]; exact ⟨le_rfl,zero_le_one⟩
    · rw [if_neg hj]
      have hτn : τ w ≠ ⊤ := fun h => hj (Or.inr h)
      have hTn : T w ≠ ⊤ := fun h => hj (Or.inl h)
      obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp hTn
      obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp hτn
      have hba := hw hτn
      rw [← ha, ← hb, WithTop.coe_le_coe] at hba
      have hle : (r w : ℝ) ≤ (t w : ℝ) := by
        simpa only [r,t,← ha,← hb,WithTop.untopD_coe] using NNReal.coe_le_coe.mpr hba
      exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by
        linarith [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (NNReal.coe_nonneg (t w)),
          mul_nonneg hu (sub_nonneg.mpr hle)])⟩
  have hRB (w : Ω) : 0 ≤ R w ∧ R w ≤ 1 := by
    rw [hRrep]
    by_cases hj : τ w = ⊤
    · rw [if_pos hj]; exact ⟨le_rfl,zero_le_one⟩
    · rw [if_neg hj]
      exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by
        linarith [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (NNReal.coe_nonneg (r w)),
          mul_nonpos_of_nonneg_of_nonpos hc (by linarith [hDef w hj] : X (r w) w+x ≤ 0)])⟩
  have hLi : Integrable L P := (integrable_const (1 : ℝ)).mono' hLm.aestronglyMeasurable
    (hLB.mono fun w hw => by rw [Real.norm_eq_abs, abs_of_nonneg hw.1]; exact hw.2)
  have hRi : Integrable R P := (integrable_const (1 : ℝ)).mono' hRm.aestronglyMeasurable
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hRB w).1]; exact (hRB w).2)
  refine ⟨hLm,hRm,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hLi (hLB.mono fun _ hw => hw.1),
      ← ofReal_integral_eq_lintegral_ofReal hRi (Eventually.of_forall fun w => (hRB w).1)] at hEq
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae (hLB.mono fun _ hw => hw.1))
    (integral_nonneg fun w => (hRB w).1)).mp hEq
