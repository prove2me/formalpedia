-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.finite_occupation_clock_continuous_before_integrability_horizon
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T03:45:53.51665+00:00
-- url     : https://prove2.me/submissions/0b05d036-3670-4b3e-bab8-d17c5a23c91c

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    (f : ℝ → Mass) (hf : Measurable f) (a b : Time) (hab : a < b)
    (hFin : (∫⁻ v in Icc (0 : ℝ) (b : ℝ), f v ∂(volume : Measure ℝ)) ≠ ⊤) :
    ContinuousAt (fun t : Time => ∫⁻ v in Icc (0 : ℝ) (t : ℝ), f v ∂(volume : Measure ℝ)) a := by
  let μ : Measure ℝ := volume.restrict (Icc 0 (b : ℝ))
  haveI : NullSingletonClass μ := inferInstanceAs (NullSingletonClass (volume.restrict _))
  let F (t : Time) := (Iic (t : ℝ)).indicator f
  have H (t : Time) (ht : t ≤ b) :
      (∫⁻ v, F t v ∂μ) = ∫⁻ v in Icc (0 : ℝ) (t : ℝ), f v ∂(volume : Measure ℝ) := by
    rw [lintegral_indicator measurableSet_Iic]
    have hS : Iic (t : ℝ) ∩ Icc (0 : ℝ) (b : ℝ) = Icc (0 : ℝ) (t : ℝ) := by
      ext r
      change (r ≤ (t : ℝ) ∧ (0 ≤ r ∧ r ≤ (b : ℝ))) ↔ (0 ≤ r ∧ r ≤ (t : ℝ))
      have ht' : (t : ℝ) ≤ (b : ℝ) := by exact_mod_cast ht
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht'⟩⟩
    rw [show μ.restrict (Iic (t : ℝ)) = volume.restrict (Icc (0 : ℝ) (t : ℝ)) by
      change ((volume : Measure ℝ).restrict (Icc 0 (b : ℝ))).restrict (Iic (t : ℝ)) = _
      rw [Measure.restrict_restrict measurableSet_Iic,hS]]
  have hD : Tendsto (fun t => ∫⁻ v, F t v ∂μ) (𝓝 a) (𝓝 (∫⁻ v, F a v ∂μ)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence f
    · exact Eventually.of_forall fun t => hf.indicator measurableSet_Iic
    · exact Eventually.of_forall fun t => Eventually.of_forall fun v => by
        by_cases h : v ∈ Iic (t : ℝ)
        · simp [F,Set.indicator_of_mem h]
        · simp [F,Set.indicator_of_notMem h]
    · exact hFin
    · filter_upwards [μ.ae_ne (a : ℝ)] with v hv
      have ht (B : Set ℝ) (hB : IsOpen B) (hA : (a : ℝ) ∈ B) :
          ∀ᶠ t : Time in 𝓝 a, (t : ℝ) ∈ B :=
        NNReal.continuous_coe.continuousAt.eventually (hB.mem_nhds hA)
      rcases lt_or_gt_of_ne hv with hv | hv
      · have E : ∀ᶠ t : Time in 𝓝 a, F t v = F a v := by
          filter_upwards [ht (Ioi v) isOpen_Ioi hv] with t ht'
          have Ht : v ∈ Iic (t : ℝ) := (show v < (t : ℝ) from ht').le
          have Ha : v ∈ Iic (a : ℝ) := hv.le
          simp only [F,Set.indicator_of_mem Ht,Set.indicator_of_mem Ha]
        exact tendsto_const_nhds.congr' (E.mono fun _ h => h.symm)
      · have E : ∀ᶠ t : Time in 𝓝 a, F t v = F a v := by
          filter_upwards [ht (Iio v) isOpen_Iio hv] with t ht'
          have Ht : v ∉ Iic (t : ℝ) := (show (t : ℝ) < v from ht').not_ge
          have Ha : v ∉ Iic (a : ℝ) := hv.not_ge
          simp only [F,Set.indicator_of_notMem Ht,Set.indicator_of_notMem Ha]
        exact tendsto_const_nhds.congr' (E.mono fun _ h => h.symm)
  rw [H a hab.le] at hD
  apply hD.congr'
  filter_upwards [Iio_mem_nhds hab] with t ht
  exact H t ht.le
