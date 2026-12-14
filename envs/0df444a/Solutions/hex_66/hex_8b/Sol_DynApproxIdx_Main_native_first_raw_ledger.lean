-- Prove2me | solution 1 for DynApproxIdx.Main.native_first_raw_ledger
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:50:49.530865+00:00
-- url     : https://prove2.me/submissions/db1289a9-7f55-4700-82e4-635b2fee25c5

import Definitions.hex_3f.hex_62.Def_DynApproxIdx_Main_NativeFirstRawLedger
import Theorems.hex_84.hex_b2.Thm_DynApproxIdx_Main_native_rejected_live_frame

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.FixedScaleController (header directory)
open DynApproxIdx.Main.NativeCellCountFrame (cellsIn)
open DynApproxIdx.Main.NativeFallbackWindowCapacity (arena inverse initialTop Room perEdit peak)
open DynApproxIdx.Main.NativeEnterRejectedMode (width middle descriptor)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeFallbackLedger (counted)
open DynApproxIdx.Main.NativeFirstRawEdit (layout)

private def touched (U inv top endAt id : ℕ) : Finset ℕ :=
  Finset.Ico 128 161 ∪ {width U+id, inv+id} ∪ Finset.Ico top endAt ∪
  Finset.Ico (middle U) (middle U+3) ∪ Finset.Ico (descriptor U) (descriptor U+6)

private theorem size (U inv top endAt id E : ℕ) (growth : 18 ≤ E)
    (endBound : endAt + 18 ≤ top + E) :
    (touched U inv top endAt id).card ≤ 32 + E := by
  let A := Finset.Ico 128 161
  let B : Finset ℕ := {width U+id, inv+id}
  let C := Finset.Ico top endAt
  let D := Finset.Ico (middle U) (middle U+3)
  let F := Finset.Ico (descriptor U) (descriptor U+6)
  have pair : B.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have ab := Finset.card_union_le A B
  have abc := Finset.card_union_le (A ∪ B) C
  have abcd := Finset.card_union_le (A ∪ B ∪ C) D
  have all := Finset.card_union_le (A ∪ B ∪ C ∪ D) F
  change (A ∪ B ∪ C ∪ D ∪ F).card ≤ _
  simp only [A, C, D, F, Nat.card_Ico] at ab abc abcd all ⊢
  omega

private theorem frame (U inv top endAt id j : ℕ) (lo : 128 ≤ j)
    (outside : j ∉ touched U inv top endAt id) :
    j ∉ layout.map Prod.fst ∧ j ≠ flagCell ∧
      ¬ NativeRunRejectedEdit.writes (width U) inv (middle U) (descriptor U) top endAt id j := by
  have bound : ∀ i ∈ layout.map Prod.fst, i < 161 := by decide
  simp only [touched, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_Ico, not_or] at outside
  refine ⟨fun h => by have := bound j h; omega, by unfold flagCell header; omega, ?_⟩
  simp [NativeRunRejectedEdit.writes, NativeRawBasePublish.changed, NativeFallbackEditFrame.rootCell,
    NativeFallbackEditFrame.base, header, directory]
  omega

private theorem count {w : ℕ} (u d : ℕ → BitVec w) (A : Set ℕ) (S : Finset ℕ) (X E : ℕ)
    (budget : cellsIn u A + 32 ≤ (X : ℕ∞)) (card : S.card ≤ 32+E)
    (keep : ∀ j ∈ A, j ∉ S → d j = u j) :
    cellsIn d A ≤ ((X+E : ℕ) : ℕ∞) := by
  have sub : {j | j ∈ A ∧ d j ≠ 0} ⊆ {j | j ∈ A ∧ u j ≠ 0} ∪ (↑S : Set ℕ) := by
    rintro j ⟨inA, nz⟩
    by_cases changed : j ∈ S
    · exact Or.inr changed
    · exact Or.inl ⟨inA, fun eq => nz ((keep j inA changed).trans eq)⟩
  calc
    cellsIn d A ≤ cellsIn u A + (↑S : Set ℕ).encard :=
      (Set.encard_le_encard sub).trans (Set.encard_union_le _ _)
    _ ≤ cellsIn u A + ((32+E : ℕ) : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact add_le_add_right (Nat.cast_le.mpr card) _
    _ ≤ _ := by
      rw [Nat.cast_add, Nat.cast_ofNat, ← add_assoc, Nat.cast_add]
      exact add_le_add_left budget _

theorem solution : NativeFirstRawLedger.Spec := by
  intro w s k a sc M N X endAt id L c d z e U inv top threshold scale counter cells room pos
    letter alloc high singleton live keep matchEnd
  have sizeU : 256 ≤ U := room.size
  have invLow : descriptor U+6 ≤ inv := room.descriptorEnd
  have topLow : 160 < top := room.cursor
  have invBound : endAt ≤ inv := by unfold descriptor at invLow; unfold width at high; omega
  have kept (j : ℕ) (lo : 128 ≤ j) (hi : j ≤ 130) :
      (d.mem j).toNat = (c.mem j).toNat := by
    have layoutLow : ∀ i ∈ layout.map Prod.fst, 130 < i := by decide
    refine (matchEnd.mem j (Or.inr lo)).trans (keep j lo
      (fun h => by have := layoutLow j h; omega) (by unfold flagCell header; omega) ?_)
    unfold descriptor at invLow
    simp [NativeRunRejectedEdit.writes, NativeRawBasePublish.changed,
      NativeFallbackEditFrame.rootCell, NativeFallbackEditFrame.base, header, directory,
      width, middle, descriptor]
    omega
  have liveD := native_rejected_live_frame (cap sc) U inv (e.radix 3) endAt (e.dictionary none)
    L (NativeRawBaseEditMeaning.edited e none 0 id) [a] z ⟨fun j => (d.mem j).toNat, [], []⟩
    live invBound (fun j lo _ _ => matchEnd.mem j (Or.inr lo))
  refine ⟨⟨(kept header (by decide) (by decide)).trans threshold,
    liveD.cursor.2.2.1, (kept (header+2) (by decide) (by decide)).trans counter⟩,
    (kept (header+1) (by decide) (by decide)).trans scale, ?_⟩
  refine ⟨U, inv, e.radix 3, endAt, e.dictionary none, L,
    NativeRawBaseEditMeaning.edited e none 0 id, liveD, pos, by omega, ?_, ?_, room.windows,
    room.remaining 1 endAt pos (by rw [one_mul]; exact (Nat.le_add_right _ _).trans alloc),
    ?_, le_rfl, room.edit, room.query⟩
  · have h : N+9 ≤ U := room.names
    omega
  · exact max_le room.radix.1 (Nat.succ_le_succ letter)
  · rw [one_mul]
    have grow : 18 ≤ perEdit s M := by unfold perEdit NativeFallbackImage.growth; omega
    refine count c.mem d.mem _ _ X (perEdit s M) (cells _) (size U inv top endAt id _ grow alloc) ?_
    intro j inSet out
    obtain ⟨outside, noFlag, noWrite⟩ := frame U inv top endAt id j inSet.1 out
    exact BitVec.eq_of_toNat_eq ((matchEnd.mem j (Or.inr inSet.1)).trans
      (keep j inSet.1 outside noFlag noWrite))
