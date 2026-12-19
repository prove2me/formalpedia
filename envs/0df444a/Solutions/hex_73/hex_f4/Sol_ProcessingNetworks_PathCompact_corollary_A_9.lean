-- Prove2me | solution 1 for ProcessingNetworks.PathCompact.corollary_A_9
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-19T05:17:53.410651+00:00
-- url     : https://prove2.me/submissions/fa1678d8-f1e2-465f-bafe-f8155acc3bc5

import Mathlib
import Definitions.hex_e0.hex_9c.Def_RBMSensitivity_IsRCLL
import Definitions.hex_20.hex_2e.Def_ProcessingNetworks_PathCompact_ConvergesUOC

open Filter Topology ProcessingNetworks.PathCompact
open scoped NNReal

private theorem rcll_of_continuous {E : Type*} [TopologicalSpace E] {x : ℝ≥0 → E}
    (hx : Continuous x) : RBMSensitivity.IsRCLL x := fun s =>
  ⟨hx.continuousWithinAt, x s, (hx.tendsto s).mono_left nhdsWithin_le_nhds⟩

theorem solution (d : ℕ) (hd : 0 < d) (A : Set (ℝ≥0 → Fin d → ℝ))
    (hcont : ∀ x ∈ A, Continuous x) (hzero : ∀ x ∈ A, x 0 = 0)
    (hLip : ∃ L : ℝ, 0 < L ∧ ∀ x ∈ A, ∀ s t : ℝ≥0,
      ∑ i, |x t i - x s i| ≤ L * |(t : ℝ) - (s : ℝ)|)
    (xs : ℕ → ℝ≥0 → Fin d → ℝ) (hxs : ∀ n, xs n ∈ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ℝ≥0 → Fin d → ℝ, Continuous y ∧
      ConvergesUOC (fun k => xs (φ k)) y := by
  obtain ⟨L, hL, hLip⟩ := hLip
  let S' : Set (ℝ≥0 → Fin d → ℝ) :=
    {f | f 0 = 0 ∧ ∀ s t : ℝ≥0, ∑ i, |f t i - f s i| ≤ L * |(t : ℝ) - (s : ℝ)|}
  have hlip : ∀ f ∈ S', LipschitzWith ⟨L, hL.le⟩ f := by
    intro f hf
    refine LipschitzWith.of_dist_le_mul (fun s t => ?_)
    have hd : dist s t = |(s:ℝ) - t| := NNReal.dist_eq s t
    show dist (f s) (f t) ≤ L * dist s t
    rw [hd, dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq]
    exact le_trans (Finset.single_le_sum (f := fun j => |f s j - f t j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)) (hf.2 t s)
  have hS'closed : IsClosed S' := by
    have h0 : IsClosed {f : ℝ≥0 → Fin d → ℝ | f 0 = 0} :=
      isClosed_eq (continuous_apply 0) continuous_const
    have h1 : IsClosed {f : ℝ≥0 → Fin d → ℝ | ∀ s t : ℝ≥0,
        ∑ i, |f t i - f s i| ≤ L * |(t : ℝ) - (s : ℝ)|} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter (fun s => isClosed_iInter (fun t => ?_))
      apply isClosed_le _ continuous_const
      have : Continuous (fun f : ℝ≥0 → Fin d → ℝ => ∑ i, |f t i - f s i|) := by fun_prop
      exact this
    exact h0.inter h1
  have hS'sub : S' ⊆ Set.pi Set.univ (fun t : ℝ≥0 => Metric.closedBall (0 : Fin d → ℝ) (L * t)) := by
    intro f hf t _
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h1 := hf.2 0 t
    have h2 : |f t i - f 0 i| ≤ ∑ j, |f t j - f 0 j| :=
      Finset.single_le_sum (f := fun j => |f t j - f 0 j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
    have h3 : f 0 = 0 := hf.1
    rw [Real.norm_eq_abs]
    have : |f t i| ≤ L * |((t:ℝ≥0):ℝ) - ((0:ℝ≥0):ℝ)| := by
      have := le_trans h2 (hf.2 0 t)
      simpa [h3] using this
    simpa using this
  have hS'compact : IsCompact S' :=
    (isCompact_univ_pi (fun t : ℝ≥0 => isCompact_closedBall (0 : Fin d → ℝ) (L * t))).of_isClosed_subset
      hS'closed hS'sub
  have hAS : ∀ x ∈ A, x ∈ S' := fun x hx => ⟨hzero x hx, hLip x hx⟩
  let S : Set C(ℝ≥0, Fin d → ℝ) := {g | (g : ℝ≥0 → Fin d → ℝ) ∈ S'}
  have hS1 : IsCompact (ContinuousMap.toFun '' S) := by
    have : ContinuousMap.toFun '' S = S' := by
      ext f
      constructor
      · rintro ⟨g, hg, rfl⟩; exact hg
      · intro hf
        exact ⟨⟨f, (hlip f hf).continuous⟩, hf, rfl⟩
    rw [this]; exact hS'compact
  have hS2 : Equicontinuous ((↑) : S → ℝ≥0 → Fin d → ℝ) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous (K := ⟨L, hL.le⟩)
    intro g
    exact hlip g g.2
  have hScompact : IsCompact S := ArzelaAscoli.isCompact_of_equicontinuous S hS1 hS2
  let xc : ℕ → C(ℝ≥0, Fin d → ℝ) := fun n => ⟨xs n, hcont _ (hxs n)⟩
  have hxc : ∀ n, xc n ∈ S := fun n => hAS _ (hxs n)
  obtain ⟨a, _, φ, hφ, hlim⟩ := hScompact.tendsto_subseq hxc
  refine ⟨φ, hφ, a, a.continuous, ?_⟩
  refine ⟨fun n => rcll_of_continuous (hcont _ (hxs _)), rcll_of_continuous a.continuous, ?_⟩
  intro t _
  have := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hlim)
    (Set.Icc 0 t) isCompact_Icc
  exact this
