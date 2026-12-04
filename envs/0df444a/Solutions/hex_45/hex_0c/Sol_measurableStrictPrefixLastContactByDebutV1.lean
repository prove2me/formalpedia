-- Prove2me | solution 1 for measurableStrictPrefixLastContactByDebutV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:49:49.665808+00:00
-- url     : https://prove2.me/submissions/97e8e0b5-6c98-428f-9ac1-bd9216c4341b

import Theorems.hex_de.hex_48.Thm_MeasurableSet_measurableSet_debut_lt
import Theorems.hex_15.hex_ca.Thm_MeasureTheory_debut_lt_iff
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set MeasureTheory
open scoped NNReal
set_option autoImplicit false

/-- A measurable random contact set has a measurable last epoch strictly before a given horizon
on a complete measure space; measurable projection is applied only to the joint contact graph. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] [P.IsComplete]
    (E : Set (NNReal × Ω)) (hE : MeasurableSet E) (t : NNReal) :
    Measurable (fun w : Ω => sSup {s : NNReal | s < t ∧ (s,w) ∈ E}) := by
  apply measurable_of_Ioi
  intro a
  let D : Set (NNReal × Ω) := {q | a < q.1 ∧ q ∈ E}
  have hD : MeasurableSet D := (measurableSet_Ioi.preimage measurable_fst).inter hE
  have heq :
      (fun w : Ω => sSup {s : NNReal | s < t ∧ (s,w) ∈ E}) ⁻¹' Ioi a =
        {w : Ω | debut D (0 : NNReal) w < t} := by
    ext w
    change a < sSup {s : NNReal | s < t ∧ (s,w) ∈ E} ↔ debut D (0 : NNReal) w < t
    rw [MeasureTheory.debut_lt_iff]
    constructor
    · intro h
      have hn : ({s : NNReal | s < t ∧ (s,w) ∈ E}).Nonempty := by
        by_contra! hEmpty
        rw [hEmpty, csSup_empty] at h
        exact (not_lt_of_ge (show 0 ≤ a from zero_le)) h
      obtain ⟨s, hs, has⟩ := exists_lt_of_lt_csSup hn h
      exact ⟨s, ⟨zero_le, hs.1⟩, has, hs.2⟩
    · rintro ⟨s, ⟨_, hst⟩, has, hsE⟩
      exact has.trans_le (le_csSup (show BddAbove {s : NNReal | s < t ∧ (s,w) ∈ E} from
        ⟨t, fun _ h => h.1.le⟩) ⟨hst, hsE⟩)
  rw [heq]
  exact hD.measurableSet_debut_lt P 0 t

