-- Prove2me | solution 1 for separated_finite_of_totallyBounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:08:57.117123+00:00
-- url     : https://prove2.me/submissions/81f2dbcb-d879-4020-a362-d3befac55122

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber

set_option autoImplicit false
open MeasureTheory Finset
variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem _root_.solution {E : Type*} [PseudoMetricSpace E]
    {s : Set E} {eps : ℝ} (heps : 0 < eps) (hs : TotallyBounded s)
    {t : Set E} (ht_sub : t ⊆ s) (ht_sep : t.Pairwise (fun x y => eps < dist x y)) :
    t.Finite := by
  -- If s is covered by finitely many ε/2-balls, any ε-separated set has bounded cardinality
  have heps2 : 0 < eps / 2 := by linarith
  obtain ⟨cover, _, hcover_finite, hcover⟩ := Metric.finite_approx_of_totallyBounded hs (eps / 2) heps2
  -- Each ε/2-ball can contain at most one point from t
  -- Define a function from t to cover: for each x ∈ t, pick a c ∈ cover with x ∈ ball(c, eps/2)
  classical
  have hmaps : ∀ x ∈ t, ∃ c ∈ cover, x ∈ Metric.ball c (eps / 2) := fun x hx => by
    have hxs := ht_sub hx
    have := hcover hxs
    simp only [Set.mem_iUnion] at this
    obtain ⟨c, hc, hxball⟩ := this
    exact ⟨c, hc, hxball⟩
  -- This function is injective
  let f : t → cover := fun ⟨x, hx⟩ => ⟨(hmaps x hx).choose, (hmaps x hx).choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ heq
    simp only [f, Subtype.mk.injEq] at heq
    -- If f x = f y = c, then x, y ∈ ball(c, eps/2), so dist x y < eps
    have hxc := (hmaps x hx).choose_spec.2
    have hyc : y ∈ Metric.ball (hmaps y hy).choose (eps / 2) := (hmaps y hy).choose_spec.2
    by_cases hxy : x = y
    · exact Subtype.ext hxy
    · exfalso
      have hsep_xy := ht_sep hx hy hxy
      have hdist : dist x y < eps := by
        have heq' : (hmaps x hx).choose = (hmaps y hy).choose := heq
        calc dist x y ≤ dist x (hmaps x hx).choose + dist (hmaps x hx).choose y := dist_triangle _ _ _
          _ < eps / 2 + eps / 2 := by
            apply add_lt_add
            · exact Metric.mem_ball.mp hxc
            · rw [heq', dist_comm]; exact Metric.mem_ball.mp hyc
          _ = eps := by ring
      linarith
  -- cover is finite, so t is finite via the injection
  have hfin_cover : Finite cover := hcover_finite
  have hfin_t : Finite t := Finite.of_injective f hf_inj
  exact Set.finite_coe_iff.mp hfin_t
