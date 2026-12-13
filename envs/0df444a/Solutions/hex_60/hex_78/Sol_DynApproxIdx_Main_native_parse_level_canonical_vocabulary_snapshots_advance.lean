-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_level_canonical_vocabulary_snapshots_advance
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T13:03:21.541836+00:00
-- url     : https://prove2.me/submissions/dbcc8c4c-f702-4c1d-ada4-c567f1a12a66

import Definitions.hex_ac.hex_58.Def_DynApproxIdx_Main_NativeParseLevelCanonicalVocabularySnapshots

open DynApproxIdx.Main.NativeParseLevelCanonicalVocabularySnapshots

theorem solution : AdvanceSpec := by
  intro H xs snapshots decs names global global' j x' snapshot' dec' name'
    hhold hj hglobal hmodel hsnapshot hdec hname j' hj'
  by_cases hsame : j' = j
  · subst j'
    simpa [Function.update] using And.intro hmodel (And.intro hsnapshot (And.intro hdec hname))
  · have hprior := hhold j' hj'
    simpa [Function.update_of_ne hsame] using
      And.intro hprior.1
        (And.intro (List.IsPrefix.trans hprior.2.1 hglobal)
          (And.intro hprior.2.2.1 hprior.2.2.2))
