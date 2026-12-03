-- Prove2me | solution 1 for APFPaper1.Source.Foundation.bill_le_of_drawsExactly
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-02T23:51:04.83233+00:00
-- url     : https://prove2.me/submissions/19650a70-2b1f-4ce1-9768-4d90a6a14c5f

import Definitions.hex_94.hex_23.Def_APFK1_FiniteRecordScore
set_option autoImplicit false
universe apfNative_u_1 apfNative_u_2 apfNative_u_3 apfNative_u_4
open APFOccupantScore.APFPaper5.K1

private theorem kept_subset_of_drawsExactly :
∀ {D : Type apfNative_u_1} {P : Type apfNative_u_2} {R : Type apfNative_u_3} {Record : Type apfNative_u_4}
  (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set.{apfNative_u_4} Record)
  (sufficient : P → Set.{apfNative_u_4} Record → D → Prop) (usesToRealize : P → D → Set.{apfNative_u_4} Record → Prop)
  (tested : D → Prop) (kept : P → Finset.{apfNative_u_4} Record) (eps : Real)
  (hdrawn :
    ∀ (p : P) (r : Record), r ∈ maintained p → ∃ S : Finset D, S.Nonempty ∧ (∀ d ∈ S, tested d) ∧
    SourceServes maintained sufficient usesToRealize p S ∧
    r ∈ sourceNeeds maintained sufficient usesToRealize S)
  (hbill :
    (∀ p : P, maintained p = (↑(kept p) : Set Record)) ∧
    ∀ p : P, (calibration (wholeResource p) : ℝ) = eps * ((kept p).card : ℝ))
  (p q : P) (S : Finset.{apfNative_u_1} D)
  (hp :
    @APFOccupantScore.APFPaper1.Source.DrawsExactly.{apfNative_u_1, apfNative_u_2, apfNative_u_4} D P Record maintained sufficient
      usesToRealize tested p S)
  (hq :
    @APFOccupantScore.APFPaper5.K1.SourceServes.{apfNative_u_1, apfNative_u_2, apfNative_u_4} D P Record maintained sufficient
      usesToRealize q S),
  kept p ⊆ kept q := by
  intro D P R Record wholeResource calibration maintained sufficient usesToRealize tested kept eps hdrawn hbill p q S hp hq
  intro a ha
  have hmaint : a ∈ maintained p := by
    rw [hbill.1 p]
    exact Finset.mem_coe.mpr ha
  obtain ⟨T, _, htested, hserve, hneed⟩ := hdrawn p a hmaint
  have hsub : T ⊆ S := fun t ht => hp.2 t (htested t ht) (hserve t ht)
  have hqmaint : a ∈ maintained q := hneed q (fun t ht => hq t (hsub ht))
  rw [hbill.1 q] at hqmaint
  exact Finset.mem_coe.mp hqmaint

theorem solution :
∀ {D : Type apfNative_u_1} {P : Type apfNative_u_2} {R : Type apfNative_u_3} {Record : Type apfNative_u_4}
  (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set.{apfNative_u_4} Record)
  (sufficient : P → Set.{apfNative_u_4} Record → D → Prop) (usesToRealize : P → D → Set.{apfNative_u_4} Record → Prop)
  (tested : D → Prop) (kept : P → Finset.{apfNative_u_4} Record) (eps : Real)
  (hdrawn :
    ∀ (p : P) (r : Record), r ∈ maintained p → ∃ S : Finset D, S.Nonempty ∧ (∀ d ∈ S, tested d) ∧
    SourceServes maintained sufficient usesToRealize p S ∧
    r ∈ sourceNeeds maintained sufficient usesToRealize S)
  (hbill :
    (∀ p : P, maintained p = (↑(kept p) : Set Record)) ∧
    ∀ p : P, (calibration (wholeResource p) : ℝ) = eps * ((kept p).card : ℝ))
  (heps : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) eps)
  (p q : P) (S : Finset.{apfNative_u_1} D)
  (hp :
    @APFOccupantScore.APFPaper1.Source.DrawsExactly.{apfNative_u_1, apfNative_u_2, apfNative_u_4} D P Record maintained sufficient
      usesToRealize tested p S)
  (hq :
    @APFOccupantScore.APFPaper5.K1.SourceServes.{apfNative_u_1, apfNative_u_2, apfNative_u_4} D P Record maintained sufficient
      usesToRealize q S),
  @LE.le.{0} Real Real.instLE (NNReal.toReal (calibration (wholeResource p)))
    (NNReal.toReal (calibration (wholeResource q))) := by
  intro D P R Record wholeResource calibration maintained sufficient usesToRealize tested kept eps hdrawn hbill heps p q S hp hq
  have hsub := kept_subset_of_drawsExactly wholeResource calibration maintained sufficient
    usesToRealize tested kept eps hdrawn hbill p q S hp hq
  have hcard : ((kept p).card : ℝ) ≤ ((kept q).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  rw [hbill.2 p, hbill.2 q]
  exact mul_le_mul_of_nonneg_left hcard heps
