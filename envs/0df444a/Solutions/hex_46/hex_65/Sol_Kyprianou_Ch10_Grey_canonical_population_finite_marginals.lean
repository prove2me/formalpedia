-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.canonical_population_finite_marginals
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T14:47:10.663646+00:00
-- url     : https://prove2.me/submissions/111f6172-71d2-478a-a8cd-e78769fe5b07

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Theorems.hex_78.hex_88.Thm_Kyprianou_Ch10_Grey_compact_projective_population_law
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (Q : Time → Measure Ω) (hprob : ∀ t, IsProbabilityMeasure (Q t))
    (hcons : ∀ s t : Time, s ≤ t → ∀ A : Set Ω, MeasurableSet[naturalPast Y s] A → Q t A = Q s A) :
    ∃ ν : Measure (Time → Mass), IsProbabilityMeasure ν ∧
      ∀ (t : Time) (J : Finset Time), (∀ j ∈ J, j ≤ t) →
        ν.map J.restrict = (Q t).map (fun w => fun j : J => Y.process j.1 w) := by
  let U (J : Finset Time) (w : Ω) := fun j : J => Y.process j.1 w
  let b (J : Finset Time) : Time := J.sup id
  obtain ⟨_,_,hCoord⟩ := Kyprianou.Ch10.Grey.population_natural_past Y
  have hu (J : Finset Time) : Measurable (U J) :=
    measurable_pi_lambda _ fun j => Y.measurable_coordinate j.1
  have hu' (J : Finset Time) : Measurable[naturalPast Y (b J),_] (U J) := by
    letI : MeasurableSpace Ω := naturalPast Y (b J)
    exact measurable_pi_lambda (U J) (fun j => hCoord _ _ (Finset.le_sup (f := id) j.2))
  let P (J : Finset Time) : ProbabilityMeasure (J → Mass) := ⟨(Q (b J)).map (U J), by
    haveI := hprob (b J)
    exact Measure.isProbabilityMeasure_map (hu J).aemeasurable⟩
  have hp (J : Finset Time) (t : Time) (ht : b J ≤ t) : (P J : Measure (J → Mass)) = (Q t).map (U J) := by
    ext B hB
    change ((Q (b J)).map (U J)) B = ((Q t).map (U J)) B
    rw [Measure.map_apply (hu J) hB, Measure.map_apply (hu J) hB]
    exact (hcons (b J) t ht _ (hu' J hB)).symm
  have hP : IsProjectiveMeasureFamily (α := fun _ : Time => Mass)
      (fun J => (P J : Measure (J → Mass))) := by
    intro I J hJI
    let r : (I → Mass) → (J → Mass) := Finset.restrict₂ (π := fun _ : Time => Mass) hJI
    change (P J : Measure (J → Mass)) = (P I : Measure (I → Mass)).map r
    have hle : b J ≤ b I := Finset.sup_mono hJI
    have he : ((Q (b I)).map (U I)).map r = (Q (b I)).map (U J) :=
      Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : Time => Mass) hJI) (hu I)
    exact (hp J (b I) hle).trans (he.symm.trans (congrArg (Measure.map r) (hp I (b I) le_rfl).symm))
  obtain ⟨ν,hν,hmap⟩ := Kyprianou.Ch10.Grey.compact_projective_population_law P hP
  refine ⟨ν,hν,?_⟩
  intro t J hJ
  rw [hmap J,hp J t (Finset.sup_le fun j hj => hJ j hj)]
