-- Prove2me | solution 1 for UnconditionalPebbling.firstPos_spec
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:03:59.715607+00:00
-- url     : https://prove2.me/submissions/b81856f0-fd3c-4d62-be7a-189a13138615

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem solution (k : Nat) (_hk : 1 ≤ k) (c : Config) (htot : 1 ≤ total k c) :
    firstPos k c < k ∧ 1 ≤ c (firstPos k c) ∧ ∀ i, i < firstPos k c → c i = 0 := by
  have hex : ∃ j, j < k ∧ 1 ≤ c j := by
    unfold total at htot
    clear _hk
    induction k with
    | zero => exact False.elim (by simp [natSum] at htot)
    | succ m ihm =>
      simp only [natSum] at htot
      by_cases hcm : 1 ≤ c m
      · exact ⟨m, Nat.lt_succ_self m, hcm⟩
      · obtain ⟨j, hjm, hcj⟩ := ihm (by omega)
        exact ⟨j, Nat.lt_succ_of_lt hjm, hcj⟩
  obtain ⟨j, hjk, hcj⟩ := hex
  have hgo : ∀ rem, rem ≤ k →
      (∀ i, i < k - rem → c i = 0) →
      let p := firstPos.go k c rem
      p < k ∧ 1 ≤ c p ∧ ∀ i, i < p → c i = 0 := by
    intro rem
    induction rem with
    | zero =>
      intro _ hall
      exact False.elim (by have h0 := hall j (by omega); omega)
    | succ r ihr =>
      intro hrk hall
      unfold firstPos.go
      dsimp only
      split
      · rename_i hpos
        exact ⟨by omega, hpos, fun i hi => hall i (by omega)⟩
      · rename_i hnotpos
        apply ihr (by omega)
        intro i hi
        by_cases hieq : i = k - 1 - r
        · subst hieq; omega
        · exact hall i (by omega)
  exact hgo k (Nat.le_refl k) (fun i hi => by omega)
