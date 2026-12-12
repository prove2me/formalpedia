-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_canonical_edit_start_prepared
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T12:35:14.784819+00:00
-- url     : https://prove2.me/submissions/3611cefa-97ad-4b18-be63-d40bd34dc966

import Definitions.hex_14.hex_7f.Def_DynApproxIdx_Main_NativeGoodCanonicalEditStartPrepared
import Theorems.hex_5a.hex_a7.Thm_DynApproxIdx_Main_native_good_edit_start_prepared
import Theorems.hex_3a.hex_2b.Thm_DynApproxIdx_Main_native_good_prepared_first_patch_window
import Theorems.hex_9e.hex_51.Thm_DynApproxIdx_Main_native_good_prepared_canonical_names_stable
import Theorems.hex_07.hex_2c.Thm_DynApproxIdx_Main_native_good_prepared_canonical_window_words

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodCanonicalEditStartPrepared
open DynApproxIdx.Main.NativeGoodCanonicalTextImage
open DynApproxIdx.Main.NativeGoodEditIngress DynApproxIdx.Main.NativeGoodEditStartPrepared
open DynApproxIdx.Main.NativeGoodPairedImage DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeGoodTextImage DynApproxIdx.Main.NativeRejectedHardQuery
open DynApproxIdx.Main.NativeEnterRejectedMode DynApproxIdx.Main.NativeLetterIngress
open DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.NativeNumericFormation
open DynApproxIdx.Main.NativePatchRelay DynApproxIdx.Main.NativeEditFringes DynApproxIdx.Main.DualPatchFringes
open DynApproxIdx.Main.FixedScaleController (PassRow)
open DynApproxIdx.Main.RangeTree.RAM

private theorem idxOf_eq_of_get? {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (a : α) (i : ℕ) (hn : l.Nodup) (h : l[i]? = some a) : l.idxOf a = i := by
  induction l generalizing i with
  | nil => simp at h
  | cons b l ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero] at h
          cases h
          rw [List.idxOf_cons]
          simp
      | succ i =>
          simp only [List.getElem?_cons_succ] at h
          have hn' : l.Nodup := (List.nodup_cons.mp hn).2
          have hnot : a ≠ b := by
            intro hab
            have hmem : b ∈ l := (List.mem_iff_getElem?).2 ⟨i, by simpa [hab] using h⟩
            exact (List.nodup_cons.mp hn).1 hmem
          have hidx := ih i hn' h
          rw [List.idxOf_cons]
          have hb : (b == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm hnot)
          simp [hb, hidx]

theorem solution : NativeGoodCanonicalEditStartPrepared.Spec := by
  intro w sc M X E N C D H U ops arenas es ts coins m paired
  intro parseTop rows xs dones decs parseNames parsed high represents fw aligned goodLive
    i e valid radix fit fitId s' sTag sRank sRaw oldMiddle newMiddle
  obtain ⟨cost, words, s₀, u, d, L', hcost, hwords, hEval, prepared⟩ :=
    native_good_edit_start_prepared (RangeTree.RAM.cap sc) fw.U fw.inv fw.B fw.top i
      fw.t fw.L fw.old ts e (NativeGoodPairedImage.state m) goodLive valid radix fit fitId
      sTag sRank sRaw oldMiddle newMiddle
  have oldNames : ∀ x ∈ fw.L, parseNames 0 x = fw.L.idxOf x := aligned
  let name' : ParseSymbol → ℕ := fun x => L'.idxOf x
  have preserve : ∀ x ∈ fw.L, name' x = parseNames 0 x := by
    intro x hx
    have hstable := native_good_prepared_canonical_names_stable
      (RangeTree.RAM.cap sc) fw.B fw.top (NativeEnterRejectedMode.width fw.U)
      (NativeEnterRejectedMode.middle fw.U) (NativeEnterRejectedMode.middle fw.U)
      (NativeEnterRejectedMode.descriptor fw.U) fw.inv i fw.t fw.L e ts s₀ u d words L'
      prepared x hx
    dsimp [name']
    exact hstable.trans (oldNames x hx).symm
  have canonical : ∀ x ∈ L', name' x = L'.idxOf x := by
    intro x hx
    rfl
  let char := ParseSymbol.letter (NativeLetterIngress.editLetter e ts i)
  have hnamed : L'[u.mem 56]? = some char := by
    simpa [char] using prepared.entered.named
  have hnodup : L'.Nodup := prepared.entered.model.2.1
  have charNamed : name' char = u.mem 56 := by
    dsimp [name']
    exact idxOf_eq_of_get? L' char (u.mem 56) hnodup hnamed
  obtain ⟨oldWords, newWords⟩ :=
    native_good_prepared_canonical_window_words
      (RangeTree.RAM.cap sc) fw.B fw.top (NativeEnterRejectedMode.width fw.U)
      (NativeEnterRejectedMode.middle fw.U) (NativeEnterRejectedMode.middle fw.U)
      (NativeEnterRejectedMode.descriptor fw.U) fw.inv i fw.t fw.L e ts s₀ u d words L'
      prepared
  have textImage : NativeGoodTextImage.Image w sc M X E N C D H U ops arenas es ts coins m :=
    ⟨paired, parseTop, rows, xs, dones, decs, parseNames, parsed, high, represents⟩
  obtain ⟨pre, suf, oldText, newText, _, _⟩ :=
    native_good_prepared_first_patch_window w sc M X E N C D H U ops arenas es ts coins m
      textImage (RangeTree.RAM.cap sc) fw.B fw.top (NativeEnterRejectedMode.width fw.U)
      (NativeEnterRejectedMode.middle fw.U) (NativeEnterRejectedMode.middle fw.U)
      (NativeEnterRejectedMode.descriptor fw.U) fw.inv i fw.t fw.L e s₀ u d words L' prepared
  have window : WindowResult ops ts fw.L parseNames e i
      (NativeEnterRejectedMode.middle fw.U) (NativeEnterRejectedMode.middle fw.U) u d L' := by
    refine ⟨⟨pre, suf, oldText, newText⟩, name', preserve, canonical, ?_⟩
    change (let char := ParseSymbol.letter (NativeLetterIngress.editLetter e ts i)
      name' char = u.mem 56 ∧
        wordsAt d.mem (NativeEnterRejectedMode.middle fw.U)
          (source (spelling L') (fun _ => false)
            (List.map name' (List.replicate e.oldLength char))) ∧
        wordsAt d.mem (NativeEnterRejectedMode.middle fw.U)
          (source (spelling L') (fun _ => false)
            (List.map name' (List.replicate e.newLength char))) )
    exact ⟨charNamed, ⟨oldWords, newWords⟩⟩
  exact ⟨cost, words, s₀, u, d, L', hcost, hwords, hEval, prepared, window⟩
