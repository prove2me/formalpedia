-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_raw_patch_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T09:56:12.302876+00:00
-- url     : https://prove2.me/submissions/96ebce78-4939-4378-b5ac-52cadecf7e06

import Definitions.hex_8e.hex_65.Def_DynApproxIdx_Main_NativeGoodPreparedRawPatchWindow

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedRawPatchWindow DynApproxIdx.Main.NativeLetterIngress
open DynApproxIdx.Main.NativeStartEditDirectory DynApproxIdx.Main.NativePatchRelay
open DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.LocalParseSplice

theorem solution : NativeGoodPreparedRawPatchWindow.Spec := by
  intro R B top wb bo bn row rb i t L e T s u d words L' prepared
  let id := u.mem 56
  let char := editLetter e T i
  have hnamed : L'[id]? = some (ParseSymbol.letter char) := by
    simpa [id, char] using prepared.entered.named
  have hspell : spelling L' id = 1 := by
    simp [spelling, hnamed, ParseSymbol.spell]
  have hsrc (n : ℕ) : source (spelling L') (fun _ => false) (List.replicate n id) =
      List.flatten (List.replicate n [id, 1, 0]) := by
    induction n with
    | zero => simp [source]
    | succ n ih =>
      rw [List.replicate_succ, List.replicate_succ]
      simp only [source, List.flatMap_cons, List.flatten_cons]
      rw [show NativeNumericFormation.triple (spelling L') (fun _ => false) id = [id, 1, 0] by
        simp [NativeNumericFormation.triple, hspell]]
      congr 1
  have hbefore : source (spelling L') (fun _ => false) (NativeStartEditDirectory.before e id) =
      List.flatten (List.replicate e.oldLength [id, 1, 0]) := by
    simpa [NativeStartEditDirectory.before] using hsrc e.oldLength
  have hafter : source (spelling L') (fun _ => false) (NativeStartEditDirectory.after e id) =
      List.flatten (List.replicate e.newLength [id, 1, 0]) := by
    simpa [NativeStartEditDirectory.after] using hsrc e.newLength
  rcases prepared.buffers with ⟨_, _, oldWords, newWords⟩
  refine ⟨hnamed, hspell, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [id, hbefore] using oldWords
  · simpa [id, hafter] using newWords
  · cases e <;> simp [NativeLetterIngress.Edit.oldLength, NativeLetterIngress.Edit.newLength]
  · cases e <;> simp [NativeLetterIngress.Edit.oldLength, NativeLetterIngress.Edit.newLength]
  · simpa [char] using prepared.entered.edit
