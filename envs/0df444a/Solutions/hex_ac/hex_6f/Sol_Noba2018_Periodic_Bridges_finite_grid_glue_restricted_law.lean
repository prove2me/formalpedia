-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.finite_grid_glue_restricted_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:23:01.992457+00:00
-- url     : https://prove2.me/submissions/9d2b3fd3-3d70-45c6-ac93-a0f1f982f040

import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω E I : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (ν : Measure E) (Y : I → Ω → E)
    (hY : ∀ i, Measurable (Y i)) (S : Ω → I) (J : Finset I)
    (hJ : ∀ w, S w ∈ J) (A : Set Ω) (hm : Measurable (fun w => Y (S w) w))
    (hA : ∀ i ∈ J, MeasurableSet (A ∩ {w | S w = i}))
    (hP : ∀ i ∈ J, (P.restrict (A ∩ {w | S w = i})).map (Y i) =
      P (A ∩ {w | S w = i}) • ν) :
    (P.restrict A).map (fun w => Y (S w) w) = P A • ν := by
  let C (i : I) := A ∩ {w | S w = i}
  have hC : A = ⋃ i ∈ J, C i := by
    ext w
    constructor
    · intro hw
      exact mem_iUnion.2 ⟨S w,mem_iUnion.2 ⟨hJ w,hw,rfl⟩⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨_,hi⟩ := mem_iUnion.mp hi
      exact hi.1
  have hmC (i : I) (hi : i ∈ J) : MeasurableSet (C i) := hA i hi
  have hD : PairwiseDisjoint (↑J : Set I) C := by
    intro i _ j _ hij
    exact disjoint_left.2 fun w hi hj => hij (hi.2.symm.trans hj.2)
  have he (B : Set E) :
      {w | Y (S w) w ∈ B} ∩ A = ⋃ i ∈ J, Y i ⁻¹' B ∩ C i := by
    ext w
    constructor
    · rintro ⟨h1,h2⟩
      exact mem_iUnion.2 ⟨S w,mem_iUnion.2 ⟨hJ w,h1,h2,rfl⟩⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨_,hi⟩ := mem_iUnion.mp hi
      refine ⟨?_,hi.2.1⟩
      change Y (S w) w ∈ B
      have hs : S w = i := hi.2.2
      rw [hs]
      exact hi.1
  ext1 B hB
  rw [Measure.map_apply hm hB,Measure.restrict_apply (hm hB)]
  change P ({w | Y (S w) w ∈ B} ∩ A) = _
  rw [he,measure_biUnion_finset
    (fun i hi j hj hne => (hD hi hj hne).mono inter_subset_right inter_subset_right)
    (fun i hi => (hY i hB).inter (hmC i hi)),Measure.smul_apply,smul_eq_mul]
  have hLaw (i : I) (hi : i ∈ J) : P (Y i ⁻¹' B ∩ C i) = P (C i)*ν B := by
    have H := congrArg (fun μ : Measure E => μ B) (hP i hi)
    rwa [Measure.map_apply (hY i) hB,Measure.restrict_apply (hY i hB),
      Measure.smul_apply,smul_eq_mul] at H
  rw [Finset.sum_congr rfl hLaw,← Finset.sum_mul,← measure_biUnion_finset hD hmC,← hC]
