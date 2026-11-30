-- Prove2me | solution 1 for PvsNP.product_local_ranges_le_checkpoints
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T23:29:35.613107+00:00
-- url     : https://prove2.me/submissions/b958d082-8cc4-4d39-bd8b-84e390d14d96

import Mathlib.Data.Set.Finite.Range
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

theorem solution
    {Slot Checkpoint : Type*} {Choice Piece : Slot → Type*}
    [Fintype Slot] [Finite Checkpoint] [∀ i, Finite (Choice i)]
    (output : (i : Slot) → Choice i → Piece i)
    (assemble : ((i : Slot) → Choice i) → Checkpoint)
    (observe : Checkpoint → (i : Slot) → Piece i)
    (agrees : ∀ (selection : (i : Slot) → Choice i) (i : Slot),
      observe (assemble selection) i = output i (selection i)) :
    (∏ i : Slot, Nat.card (Set.range (output i))) ≤ Nat.card Checkpoint := by
  classical
  let Options (i : Slot) := ↥(Set.range (output i))
  let _ (i : Slot) : Fintype (Options i) := (Set.finite_range (output i)).fintype
  let encode (options : (i : Slot) → Options i) : Checkpoint :=
    assemble (fun i => (options i).property.choose)
  have readOption (options : (i : Slot) → Options i) (i : Slot) :
      observe (encode options) i = (options i).val :=
    (agrees _ i).trans (options i).property.choose_spec
  have unique : Function.Injective encode := by
    intro first second equal
    funext i
    exact Subtype.ext ((readOption first i).symm.trans
      ((congrArg (fun x => observe x i) equal).trans (readOption second i)))
  calc
    _ = Nat.card ((i : Slot) → Options i) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]
      apply Finset.prod_congr rfl
      intro i _
      exact Nat.card_eq_fintype_card
    _ ≤ _ := Nat.card_le_card_of_injective encode unique
