-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.bounded_reciprocal_truncations_bound_tail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:51:40.862478+00:00
-- url     : https://prove2.me/submissions/e3241ee4-17ae-4b46-841b-1db9fa677df4

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Interval
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) {a B : ℝ}
    (hψ : Continuous (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)))
    (hpos : ∀ v ≥ a, 0 < Mechanism.psi T (Real.toNNReal v))
    (hB : ∀ b > a, (∫ v in a..b, (Mechanism.psi T (Real.toNNReal v))⁻¹) ≤ B) :
    (∫⁻ v in Ici a, Kyprianou.Ch10.StageD.inversePositiveMechanism T (Real.toNNReal v)
      ∂(volume : Measure ℝ)) ≤ ENNReal.ofReal B := by
  let g : ℝ → ℝ≥0∞ := fun v => Kyprianou.Ch10.StageD.inversePositiveMechanism T (Real.toNNReal v)
  let f : ℝ → ℝ := fun v => (Mechanism.psi T (Real.toNNReal v))⁻¹
  have hg : Measurable g := by
    unfold g Kyprianou.Ch10.StageD.inversePositiveMechanism
    exact Measurable.ite (measurableSet_le hψ.measurable measurable_const) measurable_const
      (ENNReal.continuous_ofReal.measurable.comp (measurable_const.div hψ.measurable))
  have hseg (b : ℝ) (hb : a < b) : (∫⁻ v in Ioc a b, g v ∂volume) ≤ ENNReal.ofReal B := by
    have hc : ContinuousOn f (Icc a b) :=
      hψ.continuousOn.inv₀ (fun v hv => (hpos v hv.1).ne')
    have hi : IntegrableOn f (Ioc a b) := (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hn : 0 ≤ᵐ[volume.restrict (Ioc a b)] f := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc a b))] with v hv
      exact inv_nonneg.mpr (hpos v hv.1.le).le
    calc
      (∫⁻ v in Ioc a b, g v ∂volume) = ∫⁻ v in Ioc a b, ENNReal.ofReal (f v) ∂volume := by
        apply setLIntegral_congr_fun measurableSet_Ioc
        intro v hv
        simp [g,f,Kyprianou.Ch10.StageD.inversePositiveMechanism, (hpos v hv.1.le).not_ge, one_div]
      _ = ENNReal.ofReal (∫ v in Ioc a b, f v ∂volume) :=
        (ofReal_integral_eq_lintegral_ofReal hi hn).symm
      _ ≤ ENNReal.ofReal B := by
        rw [← intervalIntegral.integral_of_le hb.le]
        exact ENNReal.ofReal_le_ofReal (hB b hb)
  let S (n : ℕ) := Ioc a (a + ((n : ℝ) + 1))
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_Ioc
  have hMono : Monotone (fun n => (S n).indicator g) := by
    intro m n hmn v
    have hc : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    have hsub : S m ⊆ S n := Ioc_subset_Ioc_right (by linarith)
    exact indicator_le_indicator_of_subset hsub (fun _ => bot_le) v
  have hEq : (Ioi a).indicator g = fun v => ⨆ n, (S n).indicator g v := by
    ext v
    by_cases hv : a < v
    · obtain ⟨n, hn⟩ := exists_nat_gt (v-a)
      have hvn : v ∈ S n := ⟨hv,by change v ≤ a + ((n : ℝ) + 1); linarith⟩
      rw [indicator_of_mem (show v ∈ Ioi a from hv)]
      refine le_antisymm ?_ (iSup_le fun n => indicator_le_self' (fun _ _ => bot_le) v)
      exact le_iSup_of_le n (by rw [indicator_of_mem hvn])
    · simp [S, indicator_of_notMem (show v ∉ Ioi a from hv),
        show ∀ n : ℕ, v ∉ Ioc a (a + ((n : ℝ) + 1)) from fun _ hn => hv hn.1]
  have H : (∫⁻ v in Ioi a, g v ∂volume) ≤ ENNReal.ofReal B := by
    rw [← lintegral_indicator measurableSet_Ioi, hEq,
      lintegral_iSup (fun n => hg.indicator (hS n)) hMono]
    apply iSup_le
    intro n
    rw [lintegral_indicator (hS n)]
    exact hseg (a + ((n : ℝ) + 1)) (by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith)
  change (∫⁻ v in Ici a, g v ∂volume) ≤ _
  rw [← Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a := a))]
  exact H
