-- Prove2me | solution 1 for DynStrings.Supplement.fusion_merge_copy_advances_cursor
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-04T19:38:21.194258+00:00
-- url     : https://prove2.me/submissions/64356ba1-7965-452f-aa7e-be0e75940411

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

namespace DynStrings.Supplement

section
variable {α : Type*} [DecidableEq α]

/-- The destination for one side of a split holds exactly the copied part of
the authoritative source. The first unseen key is at or above the cursor. -/
def fusionCopied (key : α → ℕ) (side : α → Prop) [DecidablePred side]
    (source : Finset α) (cursor : ℕ) : Finset α :=
  source.filter fun item => side item ∧ key item < cursor

/-- Records in either side that have yet to be copied from the source. -/
def fusionUncopied (key : α → ℕ) (source : Finset α) (cursor : ℕ) : Finset α :=
  source.filter fun item => cursor ≤ key item

theorem fusionCopied_insert (key : α → ℕ) (side : α → Prop) [DecidablePred side]
    (source : Finset α) (cursor : ℕ) (item : α) :
    fusionCopied key side (insert item source) cursor =
      if side item ∧ key item < cursor then insert item (fusionCopied key side source cursor)
      else fusionCopied key side source cursor := by
  classical
  by_cases h : side item ∧ key item < cursor
  · simp only [fusionCopied, if_pos h, Finset.filter_insert]
  · simp only [fusionCopied, if_neg h, Finset.filter_insert]

theorem fusionCopied_erase (key : α → ℕ) (side : α → Prop) [DecidablePred side]
    (source : Finset α) (cursor : ℕ) (item : α) :
    fusionCopied key side (source.erase item) cursor = (fusionCopied key side source cursor).erase item := by
  ext a
  simp only [fusionCopied, Finset.mem_filter, Finset.mem_erase]
  tauto

/-- Copy one least unseen record from the authoritative representation. The
other destination's filter is preserved automatically. -/
theorem fusionCopied_advance (key : α → ℕ) (side : α → Prop) [DecidablePred side]
    (source : Finset α) (cursor : ℕ) (item : α) (hItem : item ∈ source) (hCursor : cursor ≤ key item)
    (hNext : ∀ a ∈ source, cursor ≤ key a → key a ≤ key item → a = item) :
    fusionCopied key side source (key item + 1) =
      if side item then insert item (fusionCopied key side source cursor) else fusionCopied key side source cursor := by
  ext a
  by_cases ha : a = item
  · subst a
    have hlt : ¬ key item < cursor := by omega
    by_cases hs : side item <;> simp [fusionCopied, hs, hItem, hlt]
  · have hOld (hIn : a ∈ source) : key a < key item + 1 ↔ key a < cursor := by
      constructor
      · intro h
        by_contra hh
        exact ha (hNext a hIn (by omega) (by omega))
      · omega
    by_cases hIn : a ∈ source
    · by_cases hs : side item <;> simp [fusionCopied, hs, hIn, ha, hOld hIn]
    · by_cases hs : side item <;> simp [fusionCopied, hs, hIn, ha]

theorem fusionUncopied_advance (key : α → ℕ) (source : Finset α) (cursor : ℕ) (item : α)
    (hCursor : cursor ≤ key item)
    (hNext : ∀ a ∈ source, cursor ≤ key a → key a ≤ key item → a = item) :
    fusionUncopied key source (key item + 1) = (fusionUncopied key source cursor).erase item := by
  ext a
  simp only [fusionUncopied, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hm, hk⟩
    exact ⟨fun he => by subst a; omega, hm, by omega⟩
  · rintro ⟨hne, hm, hk⟩
    refine ⟨hm, ?_⟩
    by_contra hh
    exact hne (hNext a hm hk (by omega))

theorem fusionUncopied_advance_card (key : α → ℕ) (source : Finset α) (cursor : ℕ) (item : α)
    (hItem : item ∈ source) (hCursor : cursor ≤ key item)
    (hNext : ∀ a ∈ source, cursor ≤ key a → key a ≤ key item → a = item) :
    (fusionUncopied key source (key item + 1)).card = (fusionUncopied key source cursor).card - 1 := by
  have hMem : item ∈ fusionUncopied key source cursor := Finset.mem_filter.mpr ⟨hItem, hCursor⟩
  rw [fusionUncopied_advance key source cursor item hCursor hNext, Finset.card_erase_of_mem hMem]

theorem fusionUncopied_insert_card_le (key : α → ℕ) (source : Finset α) (cursor : ℕ) (item : α) :
    (fusionUncopied key (insert item source) cursor).card ≤ (fusionUncopied key source cursor).card + 1 := by
  have hSubset : fusionUncopied key (insert item source) cursor ⊆ insert item (fusionUncopied key source cursor) := by
    intro a ha
    obtain ⟨hm, hk⟩ := Finset.mem_filter.mp ha
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hm, hk⟩)
  exact (Finset.card_le_card hSubset).trans (Finset.card_insert_le _ _)

omit [DecidableEq α] in
theorem fusionCopied_complete (key : α → ℕ) (side : α → Prop) [DecidablePred side]
    (source : Finset α) (cursor : ℕ) (done : fusionUncopied key source cursor = ∅) :
    fusionCopied key side source cursor = source.filter side := by
  ext a
  simp only [fusionCopied, Finset.mem_filter]
  constructor
  · rintro ⟨hm, hs, _⟩
    exact ⟨hm, hs⟩
  · rintro ⟨hm, hs⟩
    refine ⟨hm, hs, ?_⟩
    by_contra hn
    have he : a ∈ fusionUncopied key source cursor := Finset.mem_filter.mpr ⟨hm, by omega⟩
    rw [done] at he
    exact Finset.notMem_empty a he

end

theorem fusionMigration_finishes (unseen afterUpdate : ℕ → ℕ) (copies limit : ℕ)
    (copiesPositive : 1 ≤ copies) (start : unseen 0 ≤ (copies - 1) * limit)
    (update : ∀ t < limit, afterUpdate t ≤ unseen t + 1)
    (copy : ∀ t < limit, unseen (t + 1) ≤ afterUpdate t - copies) :
    unseen limit = 0 := by
  have remaining (t : ℕ) (ht : t ≤ limit) : unseen t ≤ (copies - 1) * limit - (copies - 1) * t := by
    induction t with
    | zero => simpa using start
    | succ t ih =>
      rw [Nat.mul_succ]
      have hlt : t < limit := by omega
      have hOld := ih (Nat.le_of_lt hlt)
      have hUpdate := update t hlt
      have hCopy := copy t hlt
      omega
  simpa using remaining limit le_rfl

section
variable {α : Type*} [DecidableEq α]

/-- The replacement contains the copied records of both authoritative
siblings. Each sibling can advance its own key cursor. -/
def fusionMergeCopied (key : α → ℕ) (source other : Finset α) (cursor otherCursor : ℕ) : Finset α :=
  fusionCopied key (fun _ => True) source cursor ∪ fusionCopied key (fun _ => True) other otherCursor

def fusionMergeUncopied (key : α → ℕ) (source other : Finset α) (cursor otherCursor : ℕ) : Finset α :=
  fusionUncopied key source cursor ∪ fusionUncopied key other otherCursor

theorem fusionMergeCopied_comm (key : α → ℕ) (left right : Finset α) (leftCursor rightCursor : ℕ) :
    fusionMergeCopied key left right leftCursor rightCursor = fusionMergeCopied key right left rightCursor leftCursor :=
  Finset.union_comm _ _

theorem fusionMergeCopied_insert (key : α → ℕ) (source other : Finset α)
    (cursor otherCursor : ℕ) (item : α) :
    fusionMergeCopied key (insert item source) other cursor otherCursor =
      if key item < cursor then insert item (fusionMergeCopied key source other cursor otherCursor)
      else fusionMergeCopied key source other cursor otherCursor := by
  unfold fusionMergeCopied
  rw [fusionCopied_insert]
  by_cases h : key item < cursor <;> simp [h, Finset.insert_union]

theorem fusionMergeCopied_erase (key : α → ℕ) (source other : Finset α)
    (cursor otherCursor : ℕ) (item : α) (hOther : item ∉ other) :
    fusionMergeCopied key (source.erase item) other cursor otherCursor =
      if key item < cursor then (fusionMergeCopied key source other cursor otherCursor).erase item
      else fusionMergeCopied key source other cursor otherCursor := by
  have hSep : item ∉ fusionCopied key (fun _ => True) other otherCursor :=
    fun h => hOther (Finset.mem_filter.mp h).1
  by_cases h : key item < cursor
  · rw [if_pos h]
    simp only [fusionMergeCopied, fusionCopied_erase]
    ext a
    by_cases he : a = item
    · subst a
      simp [hSep]
    · simp [he]
  · rw [if_neg h]
    have hSkip : item ∉ fusionCopied key (fun _ => True) source cursor :=
      fun hm => h (Finset.mem_filter.mp hm).2.2
    simp [fusionMergeCopied, fusionCopied_erase, Finset.erase_eq_of_notMem hSkip]

/-- A payload change leaves a key's visibility at the same cursor. -/
theorem fusionMergeCopied_replace (key : α → ℕ) (source other : Finset α)
    (cursor otherCursor : ℕ) (old new : α) (sameKey : key old = key new) (hOther : old ∉ other) :
    fusionMergeCopied key (insert new (source.erase old)) other cursor otherCursor =
      if key old < cursor then insert new ((fusionMergeCopied key source other cursor otherCursor).erase old)
      else fusionMergeCopied key source other cursor otherCursor := by
  rw [fusionMergeCopied_insert, fusionMergeCopied_erase _ _ _ _ _ _ hOther, ← sameKey]
  split <;> simp_all

/-- One copy advances the chosen cursor and reduces the total work left
by exactly one. The second sibling retains its current cursor. -/
theorem fusionMergeCopy_advance (key : α → ℕ) (source other : Finset α) (cursor otherCursor : ℕ)
    (item : α) (hItem : item ∈ source) (hOther : item ∉ other) (hCursor : cursor ≤ key item)
    (hNext : ∀ a ∈ source, cursor ≤ key a → key a ≤ key item → a = item) :
    fusionMergeCopied key source other (key item + 1) otherCursor =
      insert item (fusionMergeCopied key source other cursor otherCursor) ∧
    (fusionMergeUncopied key source other (key item + 1) otherCursor).card =
      (fusionMergeUncopied key source other cursor otherCursor).card - 1 := by
  constructor
  · unfold fusionMergeCopied
    rw [fusionCopied_advance key (fun _ => True) source cursor item hItem hCursor hNext]
    simp [Finset.insert_union]
  · have hSep : item ∉ fusionUncopied key other otherCursor :=
      fun h => hOther (Finset.mem_filter.mp h).1
    have hUnion : fusionMergeUncopied key source other (key item + 1) otherCursor =
        (fusionMergeUncopied key source other cursor otherCursor).erase item := by
      simp only [fusionMergeUncopied, fusionUncopied_advance key source cursor item hCursor hNext]
      ext a
      by_cases he : a = item
      · subst a
        simp [hSep]
      · simp [he]
    have hOld : item ∈ fusionMergeUncopied key source other cursor otherCursor :=
      Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hItem, hCursor⟩)
    rw [hUnion, Finset.card_erase_of_mem hOld]

theorem fusionMergeUncopied_insert_card_le (key : α → ℕ) (source other : Finset α)
    (cursor otherCursor : ℕ) (item : α) :
    (fusionMergeUncopied key (insert item source) other cursor otherCursor).card ≤
      (fusionMergeUncopied key source other cursor otherCursor).card + 1 := by
  have subset : fusionMergeUncopied key (insert item source) other cursor otherCursor ⊆
      insert item (fusionMergeUncopied key source other cursor otherCursor) := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨hm, hk⟩ := Finset.mem_filter.mp h
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hk⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
  exact (Finset.card_le_card subset).trans (Finset.card_insert_le _ _)

theorem fusionMergeUncopied_erase_card_le (key : α → ℕ) (source other : Finset α)
    (cursor otherCursor : ℕ) (item : α) :
    (fusionMergeUncopied key (source.erase item) other cursor otherCursor).card ≤
      (fusionMergeUncopied key source other cursor otherCursor).card := by
  apply Finset.card_le_card
  intro a ha
  rcases Finset.mem_union.mp ha with h | h
  · obtain ⟨hm, hk⟩ := Finset.mem_filter.mp h
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hm).2, hk⟩)
  · exact Finset.mem_union_right _ h

theorem fusionMergeCopied_complete (key : α → ℕ) (source other : Finset α)
    (cursor otherCursor : ℕ) (done : fusionMergeUncopied key source other cursor otherCursor = ∅) :
    fusionMergeCopied key source other cursor otherCursor = source ∪ other := by
  obtain ⟨left, right⟩ := Finset.union_eq_empty.mp done
  unfold fusionMergeCopied
  rw [fusionCopied_complete key _ _ _ left, fusionCopied_complete key _ _ _ right]
  simp

end

/-- A merge with migration slack completes by its deadline. Its two
authoritative nodes retain the minimum degree and the replacement fits
throughout. Capacity and the number of copies per round are explicit. -/
theorem fusionMerge_finishes_with_slack (left right unseen afterUpdate : ℕ → ℕ)
    (degree capacity copies rounds : ℕ)
    (copiesPositive : 1 ≤ copies) (initialLeft : degree + rounds ≤ left 0)
    (initialRight : degree + rounds ≤ right 0)
    (capacitySlack : left 0 + right 0 + rounds ≤ capacity)
    (copySlack : left 0 + right 0 ≤ (copies - 1) * rounds)
    (backlogStart : unseen 0 ≤ left 0 + right 0)
    (leftStep : ∀ t < rounds, left t ≤ left (t + 1) + 1)
    (rightStep : ∀ t < rounds, right t ≤ right (t + 1) + 1)
    (sizeStep : ∀ t < rounds, left (t + 1) + right (t + 1) ≤ left t + right t + 1)
    (update : ∀ t < rounds, afterUpdate t ≤ unseen t + 1)
    (copy : ∀ t < rounds, unseen (t + 1) ≤ afterUpdate t - copies) :
    unseen rounds = 0 ∧ ∀ t ≤ rounds, degree ≤ left t ∧ degree ≤ right t ∧ left t + right t ≤ capacity := by
  have slack (t : ℕ) (ht : t ≤ rounds) :
      left 0 ≤ left t + t ∧ right 0 ≤ right t + t ∧ left t + right t ≤ left 0 + right 0 + t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have ht' : t < rounds := by omega
      obtain ⟨hl, hr, hs⟩ := ih ht'.le
      have hLeft := leftStep t ht'
      have hRight := rightStep t ht'
      have hSize := sizeStep t ht'
      exact ⟨by omega, by omega, by omega⟩
  refine ⟨fusionMigration_finishes unseen afterUpdate copies rounds copiesPositive
    (backlogStart.trans copySlack) update copy, ?_⟩
  intro t ht
  obtain ⟨hl, hr, hs⟩ := slack t ht
  exact ⟨by omega, by omega, by omega⟩

end DynStrings.Supplement

open DynStrings.Supplement

theorem solution
    {α : Type} [DecidableEq α] (key : α → ℕ) (source other : Finset α)
    (cursor otherCursor : ℕ) (item : α)
    (hItem : item ∈ source) (hOther : item ∉ other) (hCursor : cursor ≤ key item)
    (hNext : ∀ a ∈ source, cursor ≤ key a → key a ≤ key item → a = item) :
    source.filter (fun a => key a < key item + 1) ∪ other.filter (fun a => key a < otherCursor) =
      insert item (source.filter (fun a => key a < cursor) ∪ other.filter (fun a => key a < otherCursor)) ∧
    (source.filter (fun a => key item + 1 ≤ key a) ∪ other.filter (fun a => otherCursor ≤ key a)).card =
      (source.filter (fun a => cursor ≤ key a) ∪ other.filter (fun a => otherCursor ≤ key a)).card - 1 := by
  simpa only [fusionMergeCopied, fusionCopied, fusionMergeUncopied, fusionUncopied, true_and] using
    fusionMergeCopy_advance key source other cursor otherCursor item hItem hOther hCursor hNext
