-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_vocabulary_faithful
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T15:15:46.881971+00:00
-- url     : https://prove2.me/submissions/7264316b-86e5-45b5-829f-09e482a44dfd

import Definitions.hex_4a.hex_2d.Def_DynApproxIdx_Main_NativeParseLevelsVocabularyFaithful
import Theorems.hex_89.hex_0d.Thm_DynApproxIdx_Main_native_faithful_by_entries

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsVocabularyFaithful
open DynApproxIdx.Main.NativeParseLevels (Image)
open DynApproxIdx.Main.NativeFaithfulExtend (vocDec vocName)
open DynApproxIdx.Main.NativeFaithfulEntries (leafOK)
open DynApproxIdx.Main.NumericParsePass (models)
open DynApproxIdx.Main.MeasuredSequence (flatten)

theorem solution : DynApproxIdx.Main.NativeParseLevelsVocabularyFaithful.Spec := by
  intro ops arenas D H top U rows xs dones decs names s j L image hj hmodel hdec hname
  have hfaith : ∀ t ∈ xs j,
      PreparedParseContexts.faithful (ops j) (vocDec L) (vocName L) (SignatureArena.encode t) := by
    intro t ht
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,faith⟩ := image.levels j hj
    simpa [hdec, hname] using faith t ht
  have hentries := (native_faithful_by_entries (ops j) (vocDec L) (vocName L) (xs j)).mp hfaith
  constructor
  · intro e he
    obtain ⟨sym, hs, _⟩ := hmodel.2.2.2 e he
    by_contra hn
    have hn' : L.length ≤ e.2 := Nat.le_of_not_gt hn
    simp [hn'] at hs
  · exact hentries
