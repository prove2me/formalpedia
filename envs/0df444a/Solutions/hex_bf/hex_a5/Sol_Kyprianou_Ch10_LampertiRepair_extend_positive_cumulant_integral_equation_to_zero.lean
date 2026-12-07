-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.extend_positive_cumulant_integral_equation_to_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:52:59.522044+00:00
-- url     : https://prove2.me/submissions/5b4f6a44-c2f2-4600-91c4-df2f0d701166

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (U : ℝ → Time → ℝ) (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (hU : ∀ t : ℝ, Continuous (U t) ∧ Monotone (U t) ∧ ∀ q, 0 ≤ U t q)
    (hm : ∀ q : Time, Measurable (fun t => U t q))
    (hD : ∀ q : Time, 0 < q → U 0 q = (q : ℝ) ∧
      ∀ t ≥ 0, HasDerivWithinAt (fun s => U s q) (-(ψ (U t q))) (Ici 0) t)
    (T : ℝ) (hT : 0 ≤ T) :
    U T 0 = ∫ s in 0..T, -(ψ (U s 0)) := by
  let G (q : Time) (s : ℝ) := -(ψ (U s q))
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  have hC (q : Time) (hq : 0 < q) : ContinuousOn (fun s => U s q) (Icc 0 T) :=
    fun s hs => ((hD q hq).2 s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hPos (q : Time) (hq : 0 < q) : U T q = (q : ℝ) + ∫ s, G q s ∂μ := by
    have H := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT (hC q hq)
      (fun s hs => ((hD q hq).2 s hs.1.le).mono (fun z hz => hs.1.le.trans hz.le))
      (((hψ.comp_continuousOn (hC q hq)).neg).intervalIntegrable_of_Icc hT)
    rw [intervalIntegral.integral_of_le hT,(hD q hq).1] at H
    change (∫ s, G q s ∂μ) = U T q - (q : ℝ) at H
    linarith
  obtain ⟨s,hs,hS⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) T).Nonempty from ⟨0,le_rfl,hT⟩) (hC 1 zero_lt_one)
  let R := U s 1
  have hR : 0 ≤ R := (hU s).2.2 1
  obtain ⟨z,hz,hZ⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) R).Nonempty from ⟨0,le_rfl,hR⟩) hψ.norm.continuousOn
  have hBd (q : Time) (hq : q ≤ 1) (r : ℝ) (hr : r ∈ Ioc (0:ℝ) T) :
      ‖G q r‖ ≤ ‖ψ z‖ := by
    have H : U r q ∈ Icc (0:ℝ) R :=
      ⟨(hU r).2.2 q,((hU r).2.1 hq).trans (hS ⟨hr.1.le,hr.2⟩)⟩
    change ‖-(ψ (U r q))‖ ≤ ‖ψ z‖
    rw [norm_neg]
    exact hZ H
  let L : Filter Time := 𝓝[Ioi (0 : Time)] (0 : Time)
  have hQL : L ≤ 𝓝 (0 : Time) := nhdsWithin_le_nhds
  have hNe : NeBot L := nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩
  letI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hInt : Tendsto (fun q : Time => ∫ s, G q s ∂μ) L (𝓝 (∫ s, G 0 s ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => ‖ψ z‖)
    · exact Eventually.of_forall fun q => (hψ.measurable.comp (hm q)).neg.aestronglyMeasurable
    · have hq : ∀ᶠ q : Time in L, q < 1 := hQL (Iio_mem_nhds zero_lt_one)
      filter_upwards [hq] with q hq
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hBd q hq.le r hr
    · exact integrable_const _
    · apply Eventually.of_forall
      intro r
      exact ((hψ.comp (hU r).1).neg.continuousAt).mono_left hQL
  have hEq : U T =ᶠ[L] fun q => (q : ℝ) + ∫ s, G q s ∂μ :=
    (show ∀ᶠ q : Time in L, 0 < q from self_mem_nhdsWithin).mono hPos
  have hC0 := (hU T).1.continuousAt.mono_left hQL
  have hR0 := (NNReal.continuous_coe.continuousAt (x := (0 : Time))).mono_left hQL |>.add hInt
  have h := tendsto_nhds_unique hC0 (hR0.congr' hEq.symm)
  rw [intervalIntegral.integral_of_le hT]
  simpa only [NNReal.coe_zero,zero_add,G] using h
