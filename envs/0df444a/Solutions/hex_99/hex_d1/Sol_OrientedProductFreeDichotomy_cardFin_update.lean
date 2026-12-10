-- Prove2me | solution 1 for OrientedProductFreeDichotomy.cardFin_update
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-10T13:24:03.914479+00:00
-- url     : https://prove2.me/submissions/f991ce3a-5ab0-464b-9853-03ebf81c7e09

import Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE

open OrientedProductFreeDichotomy

theorem solution {n : Nat} (P : Fin n → Bool) (i : Fin n) (v : Bool) :
    cardFin (updateFin P i v) + boolToNat (P i) =
      cardFin P + boolToNat v := by
  have prefixCount (k : Nat) (hk : k ≤ n) :
      cardFinAux (updateFin P i v) k hk + (if i.val < k then boolToNat (P i) else 0) =
        cardFinAux P k hk + (if i.val < k then boolToNat v else 0) := by
    induction k with
    | zero => simp [cardFinAux]
    | succ k ih =>
      have hrec := ih (Nat.le_of_succ_le hk)
      simp only [cardFinAux]
      by_cases h : k = i.val
      · have he : (⟨k, hk⟩ : Fin n) = i := Fin.ext h
        have hu : updateFin P i v i = v := if_pos rfl
        have hl : ¬ i.val < k := by omega
        have hl' : i.val < k + 1 := by omega
        simp only [if_neg hl, Nat.add_zero] at hrec
        simp only [if_pos hl', hu, he]
        omega
      · have he : (⟨k, hk⟩ : Fin n) ≠ i := fun e => h (congrArg Fin.val e)
        have hu : updateFin P i v ⟨k, hk⟩ = P ⟨k, hk⟩ := if_neg he
        have hl : i.val < k + 1 ↔ i.val < k := by omega
        simp only [hu, hl]
        omega
  simpa only [cardFin, if_pos i.isLt] using prefixCount n (Nat.le_refl n)
