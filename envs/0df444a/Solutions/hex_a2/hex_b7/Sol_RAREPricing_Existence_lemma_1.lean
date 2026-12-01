-- Prove2me | solution 1 for RAREPricing.Existence.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:11:24.875157+00:00
-- url     : https://prove2.me/submissions/5be5ce68-b403-434f-a3d5-bded5162779d

import Definitions.hex_b1.hex_bc.Def_RAREPricing_Existence_Model
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Theorems.hex_1b.hex_88.Thm_AGT_brouwer_fixed_point

namespace RAREPricing.Existence

theorem _root_.solution (m : ℕ) (hm : 1 ≤ m) (β : ℝ) (hβ : 0 < β) (C : Fin m → Set (Fin m → ℝ))
    (hC_sub : ∀ j, C j ⊆ scaledSimplex m β) (hC_closed : ∀ j, IsClosed (C j))
    (hcover : ∀ x ∈ scaledSimplex m β, ∃ j, 0 < x j ∧ x ∈ C j) :
    ∃ x ∈ scaledSimplex m β, ∀ j, x ∈ C j := by
  classical
  let E := Fin m → ℝ
  let K := stdSimplex ℝ (Fin m)
  let scale (x : E) : E := fun i => β * x i
  have hsc : Continuous scale := continuous_pi fun i => continuous_const.mul (continuous_apply i)
  have hs : Set.MapsTo scale K (scaledSimplex m β) := by
    intro x hx
    exact ⟨fun i => mul_nonneg hβ.le (hx.1 i),by simp [scale,← Finset.mul_sum,hx.2]⟩
  have hn (i : Fin m) : (C i).Nonempty := by
    let e : E := Pi.single i 1
    have he : e ∈ K := single_mem_stdSimplex _ i
    obtain ⟨j,hj,hC⟩ := hcover (scale e) (hs he)
    have hji : j = i := by
      by_contra hjne
      simpa [scale,e,Pi.single_eq_of_ne hjne] using hj
    exact ⟨scale e,hji ▸ hC⟩
  let D (x : E) (i : Fin m) := Metric.infDist (scale x) (C i)
  let S (x : E) : ℝ := ∑ i, D x i
  have hD (i : Fin m) : Continuous (fun x => D x i) :=
    (Metric.continuous_infDist_pt _).comp hsc
  have hS : Continuous S := continuous_finsetSum _ (fun i _ => hD i)
  by_contra! hex
  have hp (x : E) (hx : x ∈ K) : 0 < S x := by
    obtain ⟨i,hi⟩ := hex (scale x) (hs hx)
    have hd : 0 < D x i := (Metric.infDist_pos_iff_notMem_closure (hn i)).mp
      (by rwa [(hC_closed i).closure_eq])
    exact hd.trans_le (Finset.single_le_sum (f := D x) (fun j _ => Metric.infDist_nonneg) (Finset.mem_univ i))
  let f (x : E) : E := fun i => D x i / S x
  have hf : ContinuousOn f K := continuousOn_pi.mpr fun i =>
    (hD i).continuousOn.div hS.continuousOn (fun x hx => (hp x hx).ne')
  have hfk : Set.MapsTo f K K := fun x hx =>
    ⟨fun i => div_nonneg Metric.infDist_nonneg (hp x hx).le,
      by simp only [f,← Finset.sum_div]; exact div_self (hp x hx).ne'⟩
  obtain ⟨x,hx,hfx⟩ := AGT.brouwer_fixed_point (convex_stdSimplex ℝ (Fin m))
    (isCompact_stdSimplex ℝ (Fin m)) ⟨_,single_mem_stdSimplex ℝ ⟨0,by omega⟩⟩ f hf hfk
  obtain ⟨j,hj,hC⟩ := hcover (scale x) (hs hx)
  have hd : D x j = 0 := Metric.infDist_zero_of_mem hC
  have hzero : x j = 0 := by
    rw [← congrFun hfx j]
    simp [f,hd]
  simpa [scale,hzero] using hj


end RAREPricing.Existence
