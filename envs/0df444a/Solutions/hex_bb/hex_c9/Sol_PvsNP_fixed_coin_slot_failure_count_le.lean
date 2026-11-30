-- Prove2me | solution 1 for PvsNP.fixed_coin_slot_failure_count_le
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T01:24:01.27856+00:00
-- url     : https://prove2.me/submissions/133b531b-5aa0-45dd-a613-c85692f7ee60

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

theorem solution {Seed : Type} [Fintype Seed] [DecidableEq Seed]
    (otherSlots : ℕ) (bad : Fin (otherSlots + 1) → (Fin otherSlots → Seed) → Finset Seed)
    (cap : Fin (otherSlots + 1) → ℕ)
    (fiberBound : ∀ slot rest, (bad slot rest).card ≤ cap slot) :
    ((Finset.univ : Finset (Fin (otherSlots + 1) → Seed)).filter
        (fun tape => ∃ slot : Fin (otherSlots + 1), tape slot ∈ bad slot (slot.removeNth tape))).card ≤
      Fintype.card Seed ^ otherSlots * ∑ slot, cap slot := by
  classical
  let event (slot : Fin (otherSlots + 1)) : Finset (Fin (otherSlots + 1) → Seed) :=
    Finset.univ.filter (fun tape => tape slot ∈ bad slot (slot.removeNth tape))
  have oneSlot (slot : Fin (otherSlots + 1)) :
      (event slot).card ≤ Fintype.card Seed ^ otherSlots * cap slot := by
    let pairs := (Finset.univ : Finset (Fin otherSlots → Seed)).sigma (bad slot)
    let separate (tape : Fin (otherSlots + 1) → Seed) :
        Sigma (fun _ : (Fin otherSlots → Seed) => Seed) := ⟨slot.removeNth tape, tape slot⟩
    have intoPairs : (event slot).card ≤ pairs.card := by
      apply Finset.card_le_card_of_injOn separate
      · intro tape member
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp member).2⟩
      · intro a _ b _ same
        change (⟨slot.removeNth a, a slot⟩ : Sigma fun _ : (Fin otherSlots → Seed) => Seed) =
          ⟨slot.removeNth b, b slot⟩ at same
        have part := congrArg (fun x : Sigma fun _ : (Fin otherSlots → Seed) => Seed => (x.2, x.1)) same
        exact ((Fin.insertNthEquiv (fun _ : Fin (otherSlots + 1) => Seed) slot).symm).injective part
    refine intoPairs.trans ?_
    change (Finset.univ.sigma (bad slot)).card ≤ Fintype.card Seed ^ otherSlots * cap slot
    rw [Finset.card_sigma]
    calc
      _ ≤ ∑ _rest : Fin otherSlots → Seed, cap slot :=
        Finset.sum_le_sum fun rest _ => fiberBound slot rest
      _ = _ := by simp
  have cover : (Finset.univ.filter
      (fun tape : Fin (otherSlots + 1) → Seed =>
        ∃ slot : Fin (otherSlots + 1), tape slot ∈ bad slot (slot.removeNth tape))) =
      Finset.univ.biUnion event := by
    ext tape
    simp [event]
  rw [cover]
  calc
    (Finset.univ.biUnion event).card ≤ ∑ slot, (event slot).card := Finset.card_biUnion_le
    _ ≤ ∑ slot, Fintype.card Seed ^ otherSlots * cap slot := Finset.sum_le_sum fun slot _ => oneSlot slot
    _ = _ := by rw [Finset.mul_sum]
