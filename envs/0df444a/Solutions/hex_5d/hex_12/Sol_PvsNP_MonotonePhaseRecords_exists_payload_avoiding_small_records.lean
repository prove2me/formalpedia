-- Prove2me | solution 1 for PvsNP.MonotonePhaseRecords.exists_payload_avoiding_small_records
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T08:44:08.079056+00:00
-- url     : https://prove2.me/submissions/40e2cc87-3a67-45aa-99ca-c3346aa1d52a

import Mathlib

set_option autoImplicit false

namespace SelectiveRecordProof

theorem selective_record_fiber_cap {Bit Record : Type} [Fintype Bit] [DecidableEq Bit]
    (eligible : (Bit → Bool) → Prop) (record : (Bit → Bool) → Record)
    (owned : Record → Finset Bit) (u : ℕ)
    (enough : ∀ x, eligible x → u ≤ (owned (record x)).card)
    (agrees : ∀ x y, eligible x → eligible y → record x = record y →
      ∀ i ∈ owned (record x), x i = y i)
    (r : Record) :
    (by
      classical
      exact ((Finset.univ : Finset (Bit → Bool)).filter
        (fun x => eligible x ∧ record x = r)).card) ≤ 2^(Fintype.card Bit-u) := by
  classical
  let fiber := (Finset.univ : Finset (Bit → Bool)).filter (fun x => eligible x ∧ record x = r)
  by_cases has : fiber.Nonempty
  · obtain ⟨first, member⟩ := has
    have firstInfo := (Finset.mem_filter.mp member).2
    have size : u ≤ (owned r).card := by simpa only [firstInfo.2] using enough first firstInfo.1
    let unseen := (Finset.univ : Finset Bit) \ owned r
    let code (x : ↥fiber) : ↥unseen → Bool := fun i => x.val i.val
    have injective : Function.Injective code := by
      intro x y same
      have hx := (Finset.mem_filter.mp x.property).2
      have hy := (Finset.mem_filter.mp y.property).2
      apply Subtype.ext
      funext i
      by_cases ho : i ∈ owned r
      · exact agrees x.val y.val hx.1 hy.1 (hx.2.trans hy.2.symm) i (hx.2.symm ▸ ho)
      · exact congrFun same ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ho⟩⟩
    have bound := Fintype.card_le_of_injective code injective
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_coe] at bound
    have small : unseen.card ≤ Fintype.card Bit-u := by
      rw [show unseen.card = Fintype.card Bit-(owned r).card by
        simp only [unseen, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]]
      exact Nat.sub_le_sub_left size _
    exact bound.trans (Nat.pow_le_pow_right (by decide : 0 < 2) small)
  · have none : fiber = ∅ := Finset.not_nonempty_iff_eq_empty.mp has
    change fiber.card ≤ _
    simp [none]

/-- A single Boolean payload avoids every small-record, high-ownership
event when the product of window count and record capacities is small. -/
theorem exists_payload_avoiding_small_records {Bit Window : Type}
    [Fintype Bit] [DecidableEq Bit] [Fintype Window]
    {Record : Window → Type} [∀ w, Fintype (Record w)]
    (eligible : Window → (Bit → Bool) → Prop)
    (record : ∀ w, (Bit → Bool) → Record w)
    (owned : ∀ w, Record w → Finset Bit) (u capacity : ℕ)
    (enough : ∀ w x, eligible w x → u ≤ (owned w (record w x)).card)
    (agrees : ∀ w x y, eligible w x → eligible w y → record w x = record w y →
      ∀ i ∈ owned w (record w x), x i = y i)
    (bounded : ∀ window, Fintype.card (Record window) ≤ capacity)
    (large : Fintype.card Window*capacity*2^(Fintype.card Bit-u) < 2^Fintype.card Bit) :
    ∃ input, ∀ window, ¬eligible window input := by
  classical
  let atWindow (w : Window) := (Finset.univ : Finset (Bit → Bool)).filter (eligible w)
  let seen := (Finset.univ : Finset Window).biUnion atWindow
  have perWindow (w : Window) : (atWindow w).card ≤ capacity*2^(Fintype.card Bit-u) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := record w) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    calc
      _ ≤ ∑ _ : Record w, 2^(Fintype.card Bit-u) := by
        apply Finset.sum_le_sum
        intro r _
        simpa only [atWindow, Finset.filter_filter] using
          selective_record_fiber_cap (eligible w) (record w) (owned w) u (enough w) (agrees w) r
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ (bounded w)
  have few : seen.card ≤ Fintype.card Window*capacity*2^(Fintype.card Bit-u) := by
    calc
      _ ≤ ∑ w : Window, (atWindow w).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Window, capacity*2^(Fintype.card Bit-u) :=
        Finset.sum_le_sum fun w _ => perWindow w
      _ = _ := by simp [Nat.mul_assoc]
  by_contra! none
  have covers : (Finset.univ : Finset (Bit → Bool)) ⊆ seen := by
    intro a _
    obtain ⟨w, present⟩ := none a
    exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, present⟩⟩
  have enoughAll : 2^Fintype.card Bit ≤ seen.card := by simpa using Finset.card_le_card covers
  omega

end SelectiveRecordProof

theorem solution {Bit Window : Type}
    [Fintype Bit] [DecidableEq Bit] [Fintype Window]
    {Record : Window → Type} [∀ w, Fintype (Record w)]
    (eligible : Window → (Bit → Bool) → Prop)
    (record : ∀ w, (Bit → Bool) → Record w)
    (owned : ∀ w, Record w → Finset Bit) (u capacity : ℕ)
    (enough : ∀ w x, eligible w x → u ≤ (owned w (record w x)).card)
    (agrees : ∀ w x y, eligible w x → eligible w y → record w x = record w y →
      ∀ i ∈ owned w (record w x), x i = y i)
    (bounded : ∀ window, Fintype.card (Record window) ≤ capacity)
    (large : Fintype.card Window*capacity*2^(Fintype.card Bit-u) < 2^Fintype.card Bit) :
    ∃ input, ∀ window, ¬eligible window input := by
  exact SelectiveRecordProof.exists_payload_avoiding_small_records eligible record owned u capacity enough agrees bounded large
