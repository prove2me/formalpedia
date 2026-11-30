-- Prove2me | solution 1 for SPGT.MinImp.minimum_imperfect_compl
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:54:14.452696+00:00
-- url     : https://prove2.me/submissions/05f94c40-f0e9-4a59-aa03-4995590c0f78

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect
import Theorems.hex_de.hex_e7.Thm_StrongPerfectGraph_Main_complement_perfect

open StrongPerfectGraph.Main

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsMinimumImperfect G) : IsMinimumImperfect Gᶜ := by
  refine ⟨⟨hG.1.2, by simpa [compl_compl] using hG.1.1⟩, fun h => hG.2.1 ?_, ?_⟩
  · simpa [compl_compl] using complement_perfect Gᶜ h
  · intro n hn H hH
    exact hG.2.2 n (by simpa using hn) H hH
