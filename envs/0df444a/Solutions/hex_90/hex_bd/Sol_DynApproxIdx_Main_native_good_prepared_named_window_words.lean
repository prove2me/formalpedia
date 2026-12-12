-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_named_window_words
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T10:25:40.978009+00:00
-- url     : https://prove2.me/submissions/16a0846f-80b1-4234-89db-5849fa556e99

import Definitions.hex_52.hex_fa.Def_DynApproxIdx_Main_NativeGoodPreparedNamedWindowWords

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodPreparedNamedWindowWords
open DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeStartEditDirectory
open DynApproxIdx.Main.NativePatchRelay DynApproxIdx.Main.NativeNumericFormation
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.LocalParseSplice

theorem solution : NativeGoodPreparedNamedWindowWords.Spec := by
  intro R B top wb bo bn row rb i t L e T s u d words L'
    prepared name hname
  let char := NativeLetterIngress.editLetter e T i
  have hmap (n : ℕ) : List.map name (List.replicate n (ParseSymbol.letter char)) = List.replicate n (u.mem 56) := by
    cases n with
    | zero => simp
    | succ n => simp [hname, char]
  rcases prepared.buffers with ⟨_, _, oldSource, newSource⟩
  constructor
  · rw [hmap]
    simpa [char, NativeStartEditDirectory.before] using oldSource
  · rw [hmap]
    simpa [char, NativeStartEditDirectory.after] using newSource
