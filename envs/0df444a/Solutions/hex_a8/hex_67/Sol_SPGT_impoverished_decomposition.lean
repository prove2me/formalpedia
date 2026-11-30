-- Prove2me | solution 1 for SPGT.impoverished_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:29:08.270345+00:00
-- url     : https://prove2.me/submissions/9166db04-b7eb-44fe-aae5-1c170cc80522

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect
import Definitions.hex_6a.hex_b8.Def_SPGT_EPLib2
import Theorems.hex_fb.hex_3a.Thm_SPGT_crst_15_7

open StrongPerfectGraph.Main SPGT

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h1 : F7 G) (h2 : F7 Gᶜ) :
    AdmitsStarCutset G ∨ (∃ x y, IsEvenPair G x y) ∨ (∃ x y, IsDominantPair G x y) ∨
      G = ⊤ :=
  SPGT.EP.impoverished (fun _ _ _ H hH C D hC hC5 hD hD5 => crst_15_7 H hH C D hC hC5 hD hD5) G h1 h2
