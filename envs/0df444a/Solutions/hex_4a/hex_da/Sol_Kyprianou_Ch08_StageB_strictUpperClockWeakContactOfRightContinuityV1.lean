-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strictUpperClockWeakContactOfRightContinuityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:46:19.655311+00:00
-- url     : https://prove2.me/submissions/98c50668-81b5-41ea-acdb-4d01a1ae35b5

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Order.LeftRightNhds

open Set Filter Topology Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem solution (f : ℝ≥0 → ℝ)
    (hf : ∀ r, ContinuousWithinAt f (Ici r) r) (a : ℝ) :
    let u := tauPlus (fun t (_ : Unit) => f t) a ()
    (∀ t : ℝ≥0, 0 < t → a < f t → u ≤ (t : WithTop ℝ≥0)) ∧
    (∀ t : ℝ≥0, 0 < t → (t : WithTop ℝ≥0) < u → f t ≤ a) ∧
    ∀ r : ℝ≥0, u = (r : WithTop ℝ≥0) → a ≤ f r := by
  dsimp only
  let U : Set (WithTop ℝ≥0) :=
    {z | ∃ s : ℝ≥0, 0 < s ∧ (s : WithTop ℝ≥0) = z ∧ a < f s}
  have hub (t : ℝ≥0) (ht : 0 < t) (hf : a < f t) : sInf U ≤ t :=
    sInf_le ⟨t, ht, rfl, hf⟩
  refine ⟨hub, ?_, ?_⟩
  · intro t ht h
    exact le_of_not_gt (fun hg => (not_lt_of_ge (hub t ht hg)) h)
  · intro r hr
    change sInf U = (r : WithTop ℝ≥0) at hr
    by_contra! hn
    have hN : {s | f s < a} ∈ 𝓝[Ici r] r := (hf r).tendsto (Iio_mem_nhds hn)
    obtain ⟨b, hb, hb'⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hN
    have hInf : sInf U < (b : WithTop ℝ≥0) := hr ▸ WithTop.coe_lt_coe.mpr hb
    obtain ⟨z, ⟨s, hs, rfl, hfs⟩, hsb⟩ := sInf_lt_iff.mp hInf
    have hcoe : (r : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) := hr ▸ hub s hs hfs
    exact (not_lt_of_ge (hb' ⟨WithTop.coe_le_coe.mp hcoe, WithTop.coe_lt_coe.mp hsb⟩).le) hfs
