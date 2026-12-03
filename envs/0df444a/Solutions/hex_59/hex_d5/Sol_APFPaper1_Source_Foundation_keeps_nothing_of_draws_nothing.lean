-- Prove2me | solution 1 for APFPaper1.Source.Foundation.keeps_nothing_of_draws_nothing
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-02T22:04:36.768498+00:00
-- url     : https://prove2.me/submissions/63f623b8-06e1-4333-8474-3213c5de21f1

import Definitions.hex_94.hex_23.Def_APFK1_FiniteRecordScore
set_option autoImplicit false
universe apfNative_u_1 apfNative_u_2 apfNative_u_4
open APFOccupantScore.APFPaper5.K1

theorem solution :
∀ {D : Type apfNative_u_1} {P : Type apfNative_u_2} {Record : Type apfNative_u_4}
  (maintained : P → Set.{apfNative_u_4} Record) (sufficient : P → Set.{apfNative_u_4} Record → D → Prop)
  (usesToRealize : P → D → Set.{apfNative_u_4} Record → Prop) (tested : D → Prop)
  (hdrawn :
    ∀ (p : P) (r : Record), r ∈ maintained p → ∃ S : Finset D, S.Nonempty ∧ (∀ d ∈ S, tested d) ∧
    SourceServes maintained sufficient usesToRealize p S ∧
    r ∈ sourceNeeds maintained sufficient usesToRealize S)
  (q : P)
  (hq :
    @APFOccupantScore.APFPaper1.Source.DrawsExactly.{apfNative_u_1, apfNative_u_2, apfNative_u_4} D P Record maintained sufficient
      usesToRealize tested q
      (@EmptyCollection.emptyCollection.{apfNative_u_1} (Finset.{apfNative_u_1} D)
        (@Finset.instEmptyCollection.{apfNative_u_1} D))),
  @Eq.{apfNative_u_4 + 1} (Set.{apfNative_u_4} Record) (maintained q)
    (@EmptyCollection.emptyCollection.{apfNative_u_4} (Set.{apfNative_u_4} Record)
      (@Set.instEmptyCollection.{apfNative_u_4} Record)) := by
  intro D P Record maintained sufficient usesToRealize tested hdrawn q hq
  by_contra hne
  obtain ⟨r, hr⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨T, hT, htested, hserve, _⟩ := hdrawn q r hr
  obtain ⟨d, hd⟩ := hT
  have hmem : d ∈ (∅ : Finset D) := hq.2 d (htested d hd) (hserve d hd)
  exact absurd hmem (by simp)
