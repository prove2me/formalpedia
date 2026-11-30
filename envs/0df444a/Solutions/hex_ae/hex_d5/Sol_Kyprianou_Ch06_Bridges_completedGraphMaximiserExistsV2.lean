-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.completedGraphMaximiserExistsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:58:51.051815+00:00
-- url     : https://prove2.me/submissions/8277e596-4380-40e0-8b70-6c4e8ef02258

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- A bounded real path admits a completed-graph maximum epoch on a compact interval. -/
theorem solution (X : NNReal → Real) (e : NNReal)
    (_hb : BddAbove (X '' Icc 0 e)) :
    let high := sSup (X '' Icc 0 e)
    let S := {r : NNReal | r ≤ e ∧ ∀ eps : Real, 0 < eps →
      ∃ u : NNReal, u ≤ e ∧ |(u : Real) - (r : Real)| < eps ∧ high - eps < X u}
    S.Nonempty ∧ sSup S ≤ e := by
  dsimp only
  let high := sSup (X '' Icc 0 e)
  have hn : (X '' Icc 0 e).Nonempty := ⟨X 0, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩
  let A (eps : Real) := {u : NNReal | u ∈ Icc 0 e ∧ high - eps < X u}
  have hne (eps : Real) (heps : 0 < eps) : (A eps).Nonempty := by
    obtain ⟨_, ⟨u, hu, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hn
      (show high - eps < high by linarith)
    exact ⟨u, hu, hv⟩
  let f : Filter NNReal := ⨅ eps : {r : Real // 0 < r}, 𝓟 (A eps)
  have hf : f.NeBot := by
    unfold f
    apply Filter.iInf_neBot_of_directed
    · intro a b
      refine ⟨⟨min a.val b.val, lt_min a.property b.property⟩, ?_, ?_⟩
      · apply Filter.principal_mono.mpr
        intro u hu
        exact ⟨hu.1, lt_of_le_of_lt
          (sub_le_sub_left (min_le_left a.val b.val) high) hu.2⟩
      · apply Filter.principal_mono.mpr
        intro u hu
        exact ⟨hu.1, lt_of_le_of_lt
          (sub_le_sub_left (min_le_right a.val b.val) high) hu.2⟩
    · intro a
      exact Filter.principal_neBot_iff.mpr (hne a.val a.property)
  have hfsub : f ≤ 𝓟 (Icc 0 e) :=
    (iInf_le _ ⟨1, zero_lt_one⟩).trans (Filter.principal_mono.mpr fun _ h => h.1)
  let : f.NeBot := hf
  obtain ⟨r, hr, hc⟩ := isCompact_Icc hfsub
  have hmember : r ≤ e ∧ ∀ eps : Real, 0 < eps →
      ∃ u : NNReal, u ≤ e ∧ |(u : Real) - (r : Real)| < eps ∧ high - eps < X u := by
    refine ⟨hr.2, ?_⟩
    intro eps heps
    have hle : f ≤ 𝓟 (A eps) := iInf_le (fun a : {r : Real // 0 < r} => 𝓟 (A a.val)) ⟨eps, heps⟩
    have hmem : A eps ∈ f := hle (by simp)
    have hnb : (𝓝 r ⊓ f).NeBot := hc
    have hball : Metric.ball r eps ∈ 𝓝 r ⊓ f :=
      (show 𝓝 r ⊓ f ≤ 𝓝 r from inf_le_left) (Metric.ball_mem_nhds r heps)
    have hA : A eps ∈ 𝓝 r ⊓ f :=
      (show 𝓝 r ⊓ f ≤ f from inf_le_right) hmem
    have hbne : (Metric.ball r eps ∩ A eps).Nonempty :=
      Filter.nonempty_of_mem (Filter.inter_mem hball hA)
    obtain ⟨u, hu, huA⟩ := hbne
    exact ⟨u, huA.1.2, by
      simpa only [Metric.mem_ball, NNReal.dist_eq, Real.dist_eq] using hu, huA.2⟩
  exact ⟨⟨r, hmember⟩, csSup_le ⟨r, hmember⟩ (fun _ h => h.1)⟩
