-- Prove2me | solution 1 for SteenrodSmoothing.Sections.proposition_0_7
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:37:40.324984+00:00
-- url     : https://prove2.me/submissions/394845d5-501f-4a12-aa21-a2cd7fcb322c

import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.MetricSpace.HausdorffDistance
set_option autoImplicit false
open scoped ContDiff Manifold Topology

theorem solution {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Dense {f : C(M, Y) | ContMDiff I 𝓘(ℝ, Y) ∞ f} ∧
      ∀ f : C(M, Y), HasCompactSupport f → ∀ U : Set M, IsOpen U → tsupport f ⊆ U →
        ∀ 𝒩 ∈ 𝓝 f, ∃ g ∈ 𝒩, ContMDiff I 𝓘(ℝ, Y) ∞ g ∧ tsupport g ⊆ U := by

  have happrox (f : C(M, Y)) (W : Set C(M, Y)) (hW : W ∈ 𝓝 f) :
      ∃ g ∈ W, ContMDiff I 𝓘(ℝ, Y) ∞ g ∧ tsupport g ⊆ tsupport f := by
    obtain ⟨⟨K, ε⟩, ⟨_hK, hε⟩, hsub⟩ :=
      (nhds_basis_uniformity Metric.uniformity_basis_dist.compactConvergenceUniformity).mem_iff.mp hW
    obtain ⟨g, hg, hs⟩ := f.continuous.exists_contMDiff_approx I ⊤
      (continuous_const (y := ε)) (fun _ => hε)
    exact ⟨⟨g, g.contMDiff.continuous⟩, hsub (fun x _ => hg x),
      g.contMDiff, closure_mono hs⟩
  constructor
  · intro f
    rw [mem_closure_iff_nhds]
    intro W hW
    obtain ⟨g, hg, hgd, -⟩ := happrox f W hW
    exact ⟨g, hg, hgd⟩
  · intro f _ U _ hU W hW
    obtain ⟨g, hg, hgd, hs⟩ := happrox f W hW
    exact ⟨g, hg, hgd, hs.trans hU⟩
