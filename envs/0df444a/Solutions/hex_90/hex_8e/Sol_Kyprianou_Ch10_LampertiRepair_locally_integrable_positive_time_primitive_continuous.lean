-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.locally_integrable_positive_time_primitive_continuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:52:58.330684+00:00
-- url     : https://prove2.me/submissions/aea8186d-015a-4f1c-91ca-6ff47d7370ef

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (f : ℝ → ℝ)
    (h : ∀ n : ℕ, IntegrableOn f (Ioc (0 : ℝ) (n : ℝ))) :
    Continuous (fun t : ℝ≥0 => ∫ r in Ioc (0 : ℝ) (t : ℝ), f r) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
  have hc : ContinuousOn (fun s : ℝ => ∫ r in Ioc (0 : ℝ) s, f r)
      (Icc 0 (n : ℝ)) :=
    intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc (by simp)).mpr (h n))
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) (n : ℝ) := ⟨t.coe_nonneg, hn.le⟩
  have he : ∀ᶠ s in 𝓝 t, ((s : ℝ≥0) : ℝ) ∈ Icc (0 : ℝ) (n : ℝ) := by
    have H := (NNReal.continuous_coe.continuousAt (x := t)).eventually_lt
      (show ContinuousAt (fun _ : ℝ≥0 => (n : ℝ)) t from continuousAt_const) hn
    exact H.mono fun s hs => ⟨s.coe_nonneg, hs.le⟩
  exact (hc (t : ℝ) ht).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.continuousAt, he⟩)
