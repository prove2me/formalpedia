-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.finite_occupation_limit_transports_signed_primitive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:56:24.730638+00:00
-- url     : https://prove2.me/submissions/4ae83683-1b46-41d7-ba3b-c0bdf7b5161a

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (A : Time → Mass) (u : Time) (hA : Monotone A)
    (hB : ∀ t, A t ≤ (u : Mass)) (K : ℝ → ℝ)
    (hKi : IntegrableOn K (Ioc (0 : ℝ) (u : ℝ)))
    (hZero : ∀ r ∈ Ioc (⨆ t, A t).toReal (u : ℝ), K r = 0) :
    Tendsto (fun t : Time => ∫ r in Ioc (0 : ℝ) (A t).toReal, K r)
      atTop (𝓝 (∫ r in Ioc (0 : ℝ) (u : ℝ), K r)) := by
  let a := (⨆ t, A t).toReal
  let B (r : ℝ) := ∫ s in Ioc (0 : ℝ) r, K s
  have haB : (⨆ t, A t) ≤ (u : Mass) := iSup_le hB
  have hFin : (⨆ t, A t) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top haB
  have ha : a ≤ (u : ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top haB
  have hLim : Tendsto (fun t : Time => (A t).toReal) atTop (𝓝 a) :=
    (ENNReal.continuousAt_toReal hFin).tendsto.comp (tendsto_atTop_iSup hA)
  have hc : ContinuousOn B (Icc 0 (u : ℝ)) :=
    intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc (by simp)).mpr hKi)
  have hWithin : Tendsto (fun t : Time => (A t).toReal) atTop (𝓝[Icc 0 (u : ℝ)] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hLim,Eventually.of_forall fun t =>
      ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.coe_ne_top (hB t)⟩⟩
  have hSame : B a = B (u : ℝ) := by
    change (∫ r in Ioc 0 a, K r) = ∫ r in Ioc 0 (u : ℝ), K r
    rw [← Ioc_union_Ioc_eq_Ioc ENNReal.toReal_nonneg ha,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hKi.mono_set (Ioc_subset_Ioc_right ha)) (hKi.mono_set (Ioc_subset_Ioc_left ENNReal.toReal_nonneg))]
    rw [setIntegral_congr_fun measurableSet_Ioc hZero,integral_zero,add_zero]
  have h := (hc a ⟨ENNReal.toReal_nonneg,ha⟩).tendsto.comp hWithin
  rw [hSame] at h
  exact h
