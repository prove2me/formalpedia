-- Prove2me | solution 1 for BrownOzawa517.orbit_extension
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:53:50.757594+00:00
-- url     : https://prove2.me/submissions/8c438798-f60e-47f3-921c-2e9cff34827d

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactification.StoneCech
import Definitions.hex_86.hex_19.Def_BrownOzawa_BrownOzawa517

universe u v

open BrownOzawa517
variable {G : Type u} [Group G]
variable [TopologicalSpace G] [DiscreteTopology G]
variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]
theorem solution (x : X) :
    ∃! f : StoneCech G → X, Continuous f ∧ (∀ t, f (stoneCechUnit t) = t • x) ∧
      ∀ s : G, ∀ p, f (s • p) = s • f p := by
  have hc : Continuous (fun t : G => t • x) := continuous_of_discreteTopology
  let f := stoneCechExtend hc
  have hf : Continuous f := continuous_stoneCechExtend hc
  have hu (t : G) : f (stoneCechUnit t) = t • x := stoneCechExtend_stoneCechUnit hc t
  refine ⟨f, ⟨hf, hu, fun s => ?_⟩, ?_⟩
  · have eq : f ∘ left s = (fun y => s • y) ∘ f := stoneCech_hom_ext
      (hf.comp (continuous_left s)) ((continuous_const_smul s).comp hf)
      (by funext t; simp only [Function.comp_apply, left_unit, hu, mul_smul])
    exact fun p => congrFun eq p
  · intro g hg
    exact stoneCech_hom_ext hg.1 hf (funext fun t => (hg.2.1 t).trans (hu t).symm)
