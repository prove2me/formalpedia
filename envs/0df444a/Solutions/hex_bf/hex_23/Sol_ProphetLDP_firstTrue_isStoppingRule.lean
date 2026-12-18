-- Prove2me | solution 1 for ProphetLDP.firstTrue_isStoppingRule
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:25:20.929311+00:00
-- url     : https://prove2.me/submissions/a798c8a8-6765-4aa7-a8fb-b64089aed593

import Definitions.hex_78.hex_e5.Def_ProphetLDP_Wseq
import Definitions.hex_a7.hex_02.Def_ProphetLDP_IsStoppingRule

open MeasureTheory ProphetLDP

theorem solution {n : ℕ} {S : Type} (Z : Fin n → S → Bool) :
    IsStoppingRule Z (firstTrue Z) := by
  classical
  intro i
  have hit (j : Fin n) (hj : j ≤ i) (b : Bool) :
      MeasurableSet[obsUpTo Z i] {s | Z j s = b} := by
    apply (show MeasurableSpace.comap (Z j) inferInstance ≤ obsUpTo Z i from
      le_iSup_of_le j (le_iSup_of_le hj le_rfl))
    exact ⟨{b}, measurableSet_singleton _, rfl⟩
  have he : {s | firstTrue Z s = (i : WithTop (Fin n))} =
      {s | Z i s = true} ∩ ⋂ j : {j : Fin n // j < i}, {s | Z j s = false} := by
    ext s
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
    constructor
    · intro h
      refine ⟨(Finset.mem_filter.mp (Finset.mem_of_min h)).2, ?_⟩
      intro j hj
      have := Finset.notMem_of_lt_min hj h
      simpa [firstTrue] using this
    · rintro ⟨hi, hj⟩
      unfold firstTrue
      apply le_antisymm
      · exact Finset.min_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      apply Finset.le_min
      intro j hj'
      apply WithTop.coe_le_coe.mpr
      by_contra! hlt
      have ht := (Finset.mem_filter.mp hj').2
      simp [hj j hlt] at ht
  rw [he]
  letI := obsUpTo Z i
  exact (hit i le_rfl true).inter (MeasurableSet.iInter fun j => hit j.val j.property.le false)
