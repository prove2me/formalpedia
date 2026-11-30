-- Prove2me | solution 1 for ArcKayles192.PSPACE.oddPad_outcome
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:50:57.837629+00:00
-- url     : https://prove2.me/submissions/13bee008-877d-4154-a686-fb699a57f868

import Mathlib
import Definitions.hex_a9.hex_9c.Def_ArcKayles192_PSPACE_Game
import Definitions.hex_8a.hex_67.Def_ArcKayles192_PSPACE_PosCNF
import Definitions.hex_22.hex_b1.Def_ArcKayles192_PSPACE_ReductionInstance

open ArcKayles192.PSPACE

theorem RED_allSat_oddPad (φ : PosCNF) (T : Finset (Fin φ.n)) :
    PosCNF.AllSatisfied (oddPad φ) T ↔ PosCNF.AllSatisfied φ T := by
  constructor
  · intro h j
    have hle : φ.m ≤ (oddPad φ).m := by rw [oddPad_m]; split_ifs <;> omega
    have hj : j.val < (oddPad φ).m := lt_of_lt_of_le j.isLt hle
    obtain ⟨x, hx, hxT⟩ := h ⟨j.val, hj⟩
    rw [oddPad_clause_of_lt φ ⟨j.val, hj⟩ j.isLt] at hx
    exact ⟨x, hx, hxT⟩
  · intro h j
    by_cases hj : j.val < φ.m
    · obtain ⟨x, hx, hxT⟩ := h ⟨j.val, hj⟩
      exact ⟨x, by rw [oddPad_clause_of_lt φ j hj]; exact hx, hxT⟩
    · have hm : 0 < φ.m := by
        by_contra hm0
        have he : (oddPad φ).m = φ.m := by rw [oddPad_m]; split_ifs with h1 <;> omega
        have := j.isLt; omega
      obtain ⟨x, hx, hxT⟩ := h ⟨0, hm⟩
      exact ⟨x, by rw [oddPad_clause_last φ hm j hj]; exact hx, hxT⟩

theorem RED_trueWins_oddPad (φ : PosCNF) :
    ∀ (k : ℕ) (T F : Finset (Fin φ.n)) (b : Bool),
      (Finset.univ \ (T ∪ F)).card = k →
      (PosCNF.TrueWins (oddPad φ) T F b ↔ PosCNF.TrueWins φ T F b) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T F b hk
    have e1 := PosCNF.TrueWins.eq_def (oddPad φ) T F b
    have e2 := PosCNF.TrueWins.eq_def φ T F b
    refine (Eq.to_iff e1).trans (Iff.trans ?_ (Eq.to_iff e2).symm)
    split_ifs with h1 h2 h3 h4 h5 h6
    all_goals first
      | exact RED_allSat_oddPad φ T
      | (exfalso; tauto)
      | skip
    · refine exists_congr fun x => exists_congr fun hx => ?_
      have hlt := PosCNF.card_unclaimed_lt hx (insert x T) F (Finset.insert_union (a := (x : Fin φ.n)) (s := T) (t := F))
      exact ih _ (hk ▸ hlt) (insert x T) F false rfl
    · refine forall_congr' fun x => forall_congr' fun hx => ?_
      have hlt := PosCNF.card_unclaimed_lt hx T (insert x F) (Finset.union_insert (a := (x : Fin φ.n)) (s := T) (t := F))
      exact ih _ (hk ▸ hlt) T (insert x F) true rfl

theorem solution (φ : ArcKayles192.PSPACE.PosCNF) :
    ArcKayles192.PSPACE.posCNF (ArcKayles192.PSPACE.oddPad φ) ↔
      ArcKayles192.PSPACE.posCNF φ :=
  RED_trueWins_oddPad φ _ ∅ ∅ true rfl
