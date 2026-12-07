-- Prove2me | solution 1 for FiniteEnergyPlane.exists_slice_close_of_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T17:10:13.455865+00:00
-- url     : https://prove2.me/submissions/51e0f78d-c573-493b-882d-701733d198b6

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Operator.NormedSpace



namespace FiniteEnergyPlane

open Metric

theorem exists_slice_close_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Set E) (hK : IsCompact K) (hKu : UniqueDiffOn ℝ K)
    (ε : ℝ) (hε : 0 < ε) (Φ : ℝ × E → F) (hΦ : ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ K))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε' > 0, ε' ≤ ε ∧ ∀ τ ∈ Set.Ioo (-ε') ε', ∀ z ∈ K, ‖Φ (τ, z) - Φ (0, z)‖ ≤ δ ∧
      ‖fderivWithin ℝ (fun z => Φ (τ, z)) K z - fderivWithin ℝ (fun z => Φ (0, z)) K z‖ ≤ δ := by
  classical
  set S : Set (ℝ × E) := Set.Ioo (-ε) ε ×ˢ K with hS
  set A : Set (ℝ × E) := Set.Icc (-(ε / 2)) (ε / 2) ×ˢ K with hA
  have hAS : A ⊆ S := Set.prod_mono (Set.Icc_subset_Ioo (by linarith) (by linarith)) le_rfl
  have hAc : IsCompact A := isCompact_Icc.prod hK
  have hSu : UniqueDiffOn ℝ S := UniqueDiffOn.prod (uniqueDiffOn_Ioo _ _) hKu
  have hc0 : ContinuousOn Φ A := hΦ.continuousOn.mono hAS
  have hc1 : ContinuousOn (fderivWithin ℝ Φ S) A :=
    (hΦ.continuousOn_fderivWithin hSu le_rfl).mono hAS
  obtain ⟨η0, hη0, h0⟩ := Metric.uniformContinuousOn_iff.1
    (hAc.uniformContinuousOn_of_continuous hc0) δ hδ
  obtain ⟨η1, hη1, h1⟩ := Metric.uniformContinuousOn_iff.1
    (hAc.uniformContinuousOn_of_continuous hc1) δ hδ
  set ε' := min (ε / 2) (min η0 η1) with hε'
  have hε'pos : 0 < ε' := lt_min (half_pos hε) (lt_min hη0 hη1)
  have hε'1 : ε' ≤ ε / 2 := min_le_left _ _
  have hε'2 : ε' ≤ η0 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'3 : ε' ≤ η1 := (min_le_right _ _).trans (min_le_right _ _)
  -- slice derivative
  have hslice : ∀ τ ∈ Set.Ioo (-ε) ε, ∀ z ∈ K, fderivWithin ℝ (fun z => Φ (τ, z)) K z =
      (fderivWithin ℝ Φ S (τ, z)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    intro τ hτ z hz
    have hmem : (τ, z) ∈ S := ⟨hτ, hz⟩
    have hd : HasFDerivWithinAt Φ (fderivWithin ℝ Φ S (τ, z)) S (τ, z) :=
      ((hΦ.differentiableOn (by norm_num)) _ hmem).hasFDerivWithinAt
    have hg : HasFDerivWithinAt (fun z : E => (τ, z)) (ContinuousLinearMap.inr ℝ ℝ E) K z :=
      (hasFDerivWithinAt_const τ z K).prodMk (hasFDerivWithinAt_id z K)
    have hmap : Set.MapsTo (fun z : E => (τ, z)) K S := fun w hw => ⟨hτ, hw⟩
    exact (hd.comp z hg hmap).fderivWithin (hKu z hz)
  refine ⟨ε', hε'pos, by linarith, fun τ hτ z hz => ?_⟩
  have hτA : τ ∈ Set.Icc (-(ε / 2)) (ε / 2) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hpA : (τ, z) ∈ A := ⟨hτA, hz⟩
  have h0A : ((0 : ℝ), z) ∈ A := ⟨⟨by linarith, by linarith⟩, hz⟩
  have hdist : dist (τ, z) ((0 : ℝ), z) < ε' := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    simp only [abs_nonneg, sup_of_le_left]
    exact abs_lt.2 ⟨hτ.1, hτ.2⟩
  refine ⟨?_, ?_⟩
  · have := h0 _ hpA _ h0A (lt_of_lt_of_le hdist hε'2)
    rw [dist_eq_norm] at this
    exact this.le
  · have := h1 _ hpA _ h0A (lt_of_lt_of_le hdist hε'3)
    rw [dist_eq_norm] at this
    rw [hslice τ (hAS hpA).1 z hz, hslice 0 (hAS h0A).1 z hz, ← ContinuousLinearMap.sub_comp]
    calc _ ≤ ‖fderivWithin ℝ Φ S (τ, z) - fderivWithin ℝ Φ S (0, z)‖ *
          ‖ContinuousLinearMap.inr ℝ ℝ E‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderivWithin ℝ Φ S (τ, z) - fderivWithin ℝ Φ S (0, z)‖ * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one ℝ ℝ E) (norm_nonneg _)
      _ ≤ δ := by rw [mul_one]; exact this.le

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric

theorem solution {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Set E) (hK : IsCompact K) (hKu : UniqueDiffOn ℝ K)
    (ε : ℝ) (hε : 0 < ε) (Φ : ℝ × E → F) (hΦ : ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ K))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε' > 0, ε' ≤ ε ∧ ∀ τ ∈ Set.Ioo (-ε') ε', ∀ z ∈ K, ‖Φ (τ, z) - Φ (0, z)‖ ≤ δ ∧
      ‖fderivWithin ℝ (fun z => Φ (τ, z)) K z - fderivWithin ℝ (fun z => Φ (0, z)) K z‖ ≤ δ :=
  exists_slice_close_of_contDiffOn K hK hKu ε hε Φ hΦ δ hδ
