-- Prove2me | solution 1 for RefractedLevy2010.Bridges.compactPathModulusContinuity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:38:28.234475+00:00
-- url     : https://prove2.me/submissions/27353804-dd55-44af-b68c-6e4939b96426

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem solution {I : Type*} [MetricSpace I] [CompactSpace I] (d : ℝ) :
    let M (f : C(I,ℝ)) := sSup ({0} ∪ {v : ℝ | ∃ s t : I, dist s t ≤ d ∧ v = dist (f s) (f t)})
    LipschitzWith 2 M ∧ (∀ f, 0 ≤ M f) ∧
    (∀ (f : C(I,ℝ)) (e : ℝ), 0 < e → ∃ δ > 0, ∀ s t : I, dist s t ≤ δ → dist (f s) (f t) ≤ e) := by
  intro M
  let E (f : C(I,ℝ)) : Set ℝ := {0} ∪ {v : ℝ | ∃ s t : I, dist s t ≤ d ∧ v = dist (f s) (f t)}
  have hNon (f : C(I,ℝ)) : (E f).Nonempty := ⟨0,Or.inl rfl⟩
  have hB (f : C(I,ℝ)) : BddAbove (E f) := by
    refine ⟨2*‖f‖,?_⟩
    intro v hv
    rcases hv with h|⟨s,t,hst,rfl⟩
    · have hv0 : v = 0 := h
      rw [hv0]
      positivity
    · rw [show 2*‖f‖=‖f‖+‖f‖ from by ring]
      exact (dist_triangle (f s) 0 (f t)).trans
        (add_le_add (by simpa using f.norm_coe_le_norm s)
          (by simpa [dist_comm] using f.norm_coe_le_norm t))
  have hz (f : C(I,ℝ)) : 0 ≤ M f := le_csSup (hB f) (Or.inl rfl)
  have hb (f g : C(I,ℝ)) : M f ≤ M g+2*dist f g := by
    refine csSup_le (hNon f) ?_
    intro v hv
    rcases hv with h|⟨s,t,hst,rfl⟩
    · have hv0 : v = 0 := h
      rw [hv0]
      exact add_nonneg (hz g) (mul_nonneg (by norm_num) dist_nonneg)
    · have hs := ContinuousMap.dist_apply_le_dist (f := f) (g := g) s
      have ht := ContinuousMap.dist_apply_le_dist (f := f) (g := g) t
      have hM : dist (g s) (g t) ≤ M g := le_csSup (hB g) (Or.inr ⟨s,t,hst,rfl⟩)
      have H := dist_triangle (f s) (g s) (f t)
      have H' := dist_triangle (g s) (g t) (f t)
      rw [dist_comm (g t) (f t)] at H'
      linarith only [hs,ht,hM,H,H']
  refine ⟨LipschitzWith.of_dist_le_mul ?_,hz,?_⟩
  · intro f g
    rw [Real.dist_eq]
    refine abs_le.mpr ⟨?_,?_⟩
    · have h := hb g f
      rw [dist_comm g f] at h
      norm_num
      linarith only [h]
    · have h := hb f g
      norm_num
      linarith only [h]
  · intro f e he
    have hU := CompactSpace.uniformContinuous_of_continuous f.continuous
    obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuous_iff.mp hU e he
    refine ⟨δ/2,by positivity,?_⟩
    intro s t hst
    exact (H ((hst.trans_lt (half_lt_self hδ)))).le
