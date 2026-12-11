-- Prove2me | solution 1 for Mata2024.Bridges.discountedRegulatorsFromSegmentBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:11:22.521961+00:00
-- url     : https://prove2.me/submissions/23b9fd6b-ed8c-4fcb-ac23-39fcad69abde

import Theorems.hex_8e.hex_36.Thm_Mata2024_Bridges_discountStieltjes
import Theorems.hex_31.hex_98.Thm_Mata2024_Bridges_discountTailIdentity
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (k : ℝ → ℝ) (hk : Measurable k) (hloc : LocallyIntegrable k volume)
    (a c x : ℝ) (ha : 0 < a) (hkB : ∀ t, a ≤ k t ∧ k t ≤ c)
    (L R : ℝ≥0 → ℝ)
    (hLm : Monotone L) (hL0 : 0 ≤ L 0) (hLr : ∀ t, ContinuousWithinAt L (Ici t) t)
    (hRm : Monotone R) (hR0 : 0 ≤ R 0) (hRr : ∀ t, ContinuousWithinAt R (Ici t) t)
    (τ : ℕ → ℝ≥0) (b : ℕ → ℝ≥0∞)
    (hPath : ∀ t : ℝ≥0, ENNReal.ofReal (L t) ≤ ENNReal.ofReal x +
      (∑' n, if τ n ≤ t then b n else 0) + ENNReal.ofReal (R t)) :
    let D (t : ℝ) := Real.exp (-(∫ u in (0:ℝ)..t,k u))
    let cash (A : ℝ≥0 → ℝ) := ∫⁻ t, ENNReal.ofReal (D t) ∂pathMeasure A
    cash L ≤ ENNReal.ofReal x + (∑' n, ENNReal.ofReal (D (τ n : ℝ))*b n) + cash R := by
  dsimp only
  let D (t : ℝ) := Real.exp (-(∫ u in (0:ℝ)..t,k u))
  let J (u : ℝ) := ENNReal.ofReal (k u*D u)
  let μ := volume.restrict (Ici (0:ℝ))
  have hki (s t : ℝ) : IntervalIntegrable k volume s t :=
    intervalIntegrable_iff.mpr ((hloc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hmD : Measurable D := Real.continuous_exp.measurable.comp
    ((intervalIntegral.continuous_primitive hki 0).neg.measurable)
  have hmJ : Measurable J := ENNReal.measurable_ofReal.comp (hk.mul hmD)
  have hTail (v : ℝ) (hv : 0 ≤ v) :
      (∫⁻ t in Ici v,J t) = ENNReal.ofReal (D v) := by
    have H := Mata2024.Bridges.discountTailIdentity k hk a c ha hkB v hv
    change IntegrableOn (fun t => k t*D t) (Ioi v) ∧ (∫ t in Ioi v,k t*D t) = D v at H
    unfold J
    rw [← restrict_Ioi_eq_restrict_Ici,← ofReal_integral_eq_lintegral_ofReal H.1,H.2]
    exact ae_of_all _ (fun t => mul_nonneg (ha.le.trans (hkB t).1) (Real.exp_nonneg _))
  have hJ0 : (∫⁻ t,J t ∂μ) = 1 := by rw [hTail 0 le_rfl]; simp [D]
  let F (n : ℕ) (u : ℝ) := (Ici (τ n : ℝ)).indicator (fun u => J u*b n) u
  have hmF (n : ℕ) : Measurable (F n) := (hmJ.mul_const _).indicator measurableSet_Ici
  have hF (n : ℕ) : (∫⁻ t,F n t ∂μ) = ENNReal.ofReal (D (τ n : ℝ))*b n := by
    unfold F
    rw [lintegral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (Ici_subset_Ici.mpr (τ n).coe_nonneg),lintegral_mul_const'' _ hmJ.aemeasurable,
      hTail _ (τ n).coe_nonneg]
  have hR : Measurable (fun t : ℝ => J t*ENNReal.ofReal (R t.toNNReal)) :=
    hmJ.mul (ENNReal.measurable_ofReal.comp (hRm.measurable.comp measurable_real_toNNReal))
  change (∫⁻ t,ENNReal.ofReal (D t) ∂pathMeasure L) ≤
    ENNReal.ofReal x + _ + (∫⁻ t,ENNReal.ofReal (D t) ∂pathMeasure R)
  rw [Mata2024.Bridges.discountStieltjes k hk hloc a c ha hkB L hLm hL0 hLr,
    Mata2024.Bridges.discountStieltjes k hk hloc a c ha hkB R hRm hR0 hRr]
  change (∫⁻ t, J t*ENNReal.ofReal (L t.toNNReal) ∂μ) ≤
    ENNReal.ofReal x + _ + (∫⁻ t, J t*ENNReal.ofReal (R t.toNNReal) ∂μ)
  calc
    _ ≤ ∫⁻ t, (J t*ENNReal.ofReal x+(∑' n,F n t))+J t*ENNReal.ofReal (R t.toNNReal) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have ht' : 0 ≤ t := ht
      have he (n : ℕ) : J t * (if τ n ≤ t.toNNReal then b n else 0) = F n t := by
        have hIndex : τ n ≤ t.toNNReal ↔ (τ n : ℝ) ≤ t := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht']
        by_cases h : (τ n : ℝ) ≤ t <;> simp [F,Set.indicator_apply,h,hIndex]
      have h := mul_le_mul' le_rfl (hPath t.toNNReal) (a := J t) (b := J t)
      simpa only [mul_add,ENNReal.tsum_mul_left.symm,he] using h
    _ = _ := by
      rw [lintegral_add_right _ hR,
        lintegral_add_left (show Measurable (fun t => J t*ENNReal.ofReal x) from hmJ.mul_const _),
        lintegral_mul_const'' _ hmJ.aemeasurable,hJ0,one_mul,
        lintegral_tsum (fun n => (hmF n).aemeasurable)]
      simp_rw [hF]
      rfl
