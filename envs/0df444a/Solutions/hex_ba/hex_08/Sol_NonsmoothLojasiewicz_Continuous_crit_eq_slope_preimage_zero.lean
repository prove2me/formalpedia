-- Prove2me | solution 1 for NonsmoothLojasiewicz.Continuous.crit_eq_slope_preimage_zero
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:23:57.185887+00:00
-- url     : https://prove2.me/submissions/7ffdd791-9af7-4ac8-9355-f89ca6ddf7af

import Definitions.hex_dd.hex_b5.Def_NonsmoothLojasiewicz_Continuous_slope
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.ProperSpace.Real

open Filter Topology Set
open scoped ENNReal
open NonconvexSplitting.Shared NonsmoothLojasiewicz.Continuous

set_option autoImplicit false

private theorem closed_limiting_subdiff
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) : IsClosed (LimitingSubdiff f x) := by
  let B : Set (EuclideanSpace ℝ (Fin n) × EReal × EuclideanSpace ℝ (Fin n)) :=
    {p | p.2.1 = f p.1 ∧ IsRegularSubgrad f p.1 p.2.2}
  have heq (v : EuclideanSpace ℝ (Fin n)) :
      v ∈ LimitingSubdiff f x ↔ f x ≠ ⊤ ∧ (x, f x, v) ∈ closure B := by
    constructor
    · rintro ⟨hfx, xs, vs, hxs, hfxs, hvs, hreg⟩
      refine ⟨hfx, mem_closure_iff_seq_limit.mpr ?_⟩
      exact ⟨fun k => (xs k, f (xs k), vs k), fun k => ⟨rfl, hreg k⟩,
        hxs.prodMk_nhds (hfxs.prodMk_nhds hvs)⟩
    · rintro ⟨hfx, hcl⟩
      obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
      refine ⟨hfx, fun k => (u k).1, fun k => (u k).2.2,
        hlim.fst_nhds, ?_, hlim.snd_nhds.snd_nhds, fun k => (hu k).2⟩
      have heqf : (fun k => f (u k).1) = (fun k => (u k).2.1) :=
        funext (fun k => (hu k).1.symm)
      rw [heqf]
      exact hlim.snd_nhds.fst_nhds
  by_cases hfx : f x = ⊤
  · have hEmpty : LimitingSubdiff f x = ∅ := by
      ext v
      simp [heq, hfx]
    rw [hEmpty]
    exact isClosed_empty
  · have hEq : LimitingSubdiff f x =
        (fun v => (x, f x, v)) ⁻¹' closure B := by
      ext v
      change v ∈ LimitingSubdiff f x ↔ (x, f x, v) ∈ closure B
      exact ⟨fun hv => ((heq v).mp hv).2,
        fun hv => (heq v).mpr ⟨hfx, hv⟩⟩
    rw [hEq]
    exact isClosed_closure.preimage
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))

theorem solution {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (hf : ∀ x, f x ≠ ⊥)
    (hdom : IsClosed {x | f x ≠ ⊤}) (hcont : ContinuousOn f {x | f x ≠ ⊤}) :
    crit f = NonsmoothLojasiewicz.Continuous.slope f ⁻¹' {0} := by
  ext x
  change (0 : EuclideanSpace ℝ (Fin n)) ∈ LimitingSubdiff f x ↔ NonsmoothLojasiewicz.Continuous.slope f x = 0
  constructor
  · intro hx
    apply le_antisymm
    · unfold NonsmoothLojasiewicz.Continuous.slope
      exact iInf_le_of_le 0 (iInf_le_of_le hx (by simp))
    · exact bot_le
  · intro hx
    have hcl : (0 : EuclideanSpace ℝ (Fin n)) ∈ closure (LimitingSubdiff f x) := by
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      have hlt : NonsmoothLojasiewicz.Continuous.slope f x < ENNReal.ofReal ε := by
        rw [hx]
        exact ENNReal.ofReal_pos.mpr hε
      unfold NonsmoothLojasiewicz.Continuous.slope at hlt
      simp only [iInf_lt_iff] at hlt
      obtain ⟨v, hv, hvnorm⟩ := hlt
      refine ⟨v, hv, ?_⟩
      simpa only [dist_zero_left, coe_nnnorm] using (ENNReal.coe_lt_ofReal.mp hvnorm)
    simpa only [(closed_limiting_subdiff f x).closure_eq] using hcl
