-- Prove2me | solution 1 for positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:42:14.616502+00:00
-- url     : https://prove2.me/submissions/30b8fd05-77d3-4500-bb1d-fb3f98c1d637

import Mathlib
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch03_quasiLeftContinuousAlongStoppingTimes
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} (X : NNReal → Ω → ℝ) (w : Ω) (B : Set ℝ) (hB : IsClosed B)
    (hX : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t) :
    (∀ t : NNReal, 0 < t → X t w ∈ B →
      Kyprianou.Ch03.firstHittingTime X B w ≤ (t : WithTop NNReal)) ∧
    (∀ s : NNReal, Kyprianou.Ch03.firstHittingTime X B w = (s:WithTop NNReal) → X s w ∈ B) := by

  let S := {t : NNReal | 0 < t ∧ X t w ∈ B}
  have hS : BddBelow S := ⟨0,fun _ _ => zero_le⟩
  change (∀ t : NNReal, 0 < t → X t w ∈ B →
    sInf ((fun t : NNReal => (t : WithTop NNReal)) '' S) ≤ t) ∧ _
  refine ⟨?_,?_⟩
  · intro t ht htB
    exact sInf_le ⟨t,⟨ht,htB⟩,rfl⟩
  · intro t hn
    change sInf ((fun z : NNReal => (z : WithTop NNReal)) '' S) = t at hn
    have hne : S.Nonempty := by
      by_contra! he
      exact WithTop.coe_ne_top (by simpa only [he, image_empty, sInf_empty] using hn.symm)
    rw [← WithTop.coe_sInf' hne hS,WithTop.coe_inj] at hn
    have hcl : t ∈ closure S := hn ▸ csInf_mem_closure hne hS
    have hsub : S ⊆ Ici t := by
      intro u hu
      exact hn ▸ csInf_le hS hu
    have hc := ((hX t).mono hsub).mem_closure hcl (show MapsTo (fun u => X u w) S B from fun u hu => hu.2)
    rwa [hB.closure_eq] at hc
