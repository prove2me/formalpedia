-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.unionCardFin_append_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:00:00.821098+00:00
-- url     : https://prove2.me/submissions/74f3d016-0fab-47d5-a329-82bea8d3da5b

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp
theorem solution {n : Nat} (A B : List (Fin n → Bool)) :
    unionCardFin (A ++ B) ≤ unionCardFin A + unionCardFin B := by
  have hmono : ∀ (m : Nat) (f g : Nat → Nat), (∀ i, i < m → f i ≤ g i) → sumNat m f ≤ sumNat m g := by
    intro m f g h
    induction m with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      simp only [sumNat]
      have := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have := h k (Nat.lt_succ_self k)
      omega
  have hor : ∀ (p q : Fin n → Bool), countFin n (fun v => p v || q v) ≤ countFin n p + countFin n q := by
    intro p q
    unfold countFin sumFin
    rw [← sumNat_add]
    apply hmono
    intro i hi
    simp only [hi, ↓reduceDIte]
    by_cases h1 : p ⟨i, hi⟩ = true <;> by_cases h2 : q ⟨i, hi⟩ = true <;> simp_all
  have e : unionMemFin (A ++ B) = fun v => unionMemFin A v || unionMemFin B v := by
    funext v; simp [unionMemFin, List.any_append]
  unfold unionCardFin; rw [e]; exact hor _ _
