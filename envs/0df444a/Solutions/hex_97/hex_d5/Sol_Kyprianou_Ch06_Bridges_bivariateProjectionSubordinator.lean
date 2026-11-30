-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.bivariateProjectionSubordinator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:04:27.426325+00:00
-- url     : https://prove2.me/submissions/13b4a719-7259-470e-98c1-78d96e36a805

import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Monotone continuous scalar projections preserving ordered differences inherit the scalar subordinator laws from joint bivariate increments. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : NNReal → Ω → NNReal × NNReal)
    (h : Kyprianou.Ch06.IsBivariateSubordinator P S)
    (p : NNReal × NNReal → ℝ) (hp : Continuous p) (hm : Monotone p)
    (hz : p (0,0) = 0)
    (hd : ∀ a b : NNReal × NNReal, b ≤ a → p (a-b) = p a-p b) :
    Kyprianou.Ch06.IsSubordinatorProcess P (fun t w => p (S t w)) := by
  rcases h with ⟨hmeas,hzero,hmono,hstat,hind,hreg⟩
  have ho : ∀ᵐ w ∂P, Monotone (fun t => S t w) := by
    filter_upwards [hmono] with w hw
    intro a b hab
    exact ⟨hw.1 hab,hw.2 hab⟩
  refine ⟨⟨fun t => hp.measurable.comp (hmeas t),?_,?_,?_,?_⟩,?_⟩
  · filter_upwards [hzero] with w hw
    rw [hw,hz]
  · intro s t
    have he : (fun w => p (S (s+t) w)-p (S s w)) =ᵐ[P]
        (fun w => p (S (s+t) w-S s w)) := by
      filter_upwards [ho] with w hw
      exact (hd _ _ (hw (le_add_right (le_refl s)))).symm
    have hsub : Measurable (fun w => S (s+t) w-S s w) := by
      have hcont : Continuous (fun z : NNReal × NNReal => z.1-z.2) := by
        fun_prop
      exact (hcont.measurable.comp (((hmeas (s+t)).fst).prodMk ((hmeas s).fst))).prodMk
        (hcont.measurable.comp (((hmeas (s+t)).snd).prodMk ((hmeas s).snd)))
    rw [Measure.map_congr he]
    change P.map (p ∘ fun w => S (s+t) w-S s w) = P.map (p ∘ S t)
    rw [← Measure.map_map hp.measurable hsub, hstat, Measure.map_map hp.measurable (hmeas t)]
  · intro k times ht A hA
    have he : ∀ i : Fin k, (fun w => p (S (times i.succ) w)-p (S (times i.castSucc) w)) =ᵐ[P]
        (fun w => p (S (times i.succ) w-S (times i.castSucc) w)) := by
      intro i
      filter_upwards [ho] with w hw
      exact (hd _ _ (hw (ht.monotone (Fin.castSucc_le_succ i)))).symm
    have hall : P {w | ∀ i : Fin k, p (S (times i.succ) w)-p (S (times i.castSucc) w) ∈ A i} =
        P {w | ∀ i : Fin k, S (times i.succ) w-S (times i.castSucc) w ∈ p ⁻¹' A i} := by
      apply measure_congr
      filter_upwards [ae_all_iff.mpr he] with w hw
      change (∀ i : Fin k, p (S (times i.succ) w)-p (S (times i.castSucc) w) ∈ A i) =
        (∀ i : Fin k, p (S (times i.succ) w-S (times i.castSucc) w) ∈ A i)
      exact propext (forall_congr' (fun i => by rw [hw i]))
    rw [hall,hind k times ht (fun i => p ⁻¹' A i) (fun i => hp.measurable (hA i))]
    apply Finset.prod_congr rfl
    intro i _
    apply measure_congr
    filter_upwards [he i] with w hw
    change (p (S (times i.succ) w-S (times i.castSucc) w) ∈ A i) =
      (p (S (times i.succ) w)-p (S (times i.castSucc) w) ∈ A i)
    rw [hw]
  · filter_upwards [hreg] with w hw
    intro t
    refine ⟨hp.continuousAt.comp_continuousWithinAt (hw t).1,?_⟩
    rcases (hw t).2 with h0 | ⟨x,hx⟩
    · exact Or.inl h0
    · exact Or.inr ⟨p x,hp.continuousAt.tendsto.comp hx⟩
  · filter_upwards [ho] with w hw
    exact hm.comp hw
