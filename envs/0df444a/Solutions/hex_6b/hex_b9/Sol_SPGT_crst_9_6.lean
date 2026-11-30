-- Prove2me | solution 1 for SPGT.crst_9_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:34.421215+00:00
-- url     : https://prove2.me/submissions/dd65dbc0-496c-4b3e-ae82-b2ed05617524

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect
import Theorems.hex_3b.hex_26.Thm_SPGT_S9_k4_appearance_bridge
import Theorems.hex_48.hex_a5.Thm_StrongPerfectGraph_DoubleSplit_degenerate_K4_decomposition

open StrongPerfectGraph.Main SPGT

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (h1 : ¬ AppearsK4Nondegenerate G) (h2 : ¬ AppearsK4Nondegenerate Gᶜ)
    (h3 : ¬ ContainsLK33 G) :
    IsDoubleSplit G ∨ AdmitsBalancedSkewPartition G ∨ IsProperTwoJoin G ∨ IsProperTwoJoin Gᶜ ∨
      (¬ AppearsK4 G ∧ ¬ AppearsK4 Gᶜ) := by
  have b1 := SPGT.S9.k4_appearance_bridge G
  have b2 := SPGT.S9.k4_appearance_bridge Gᶜ
  have hK : IsEmpty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ↪g G) :=
    ⟨fun e => h3 ⟨e⟩⟩
  rcases StrongPerfectGraph.DoubleSplit.degenerate_K4_decomposition G hG
      ⟨fun h => h1 (b1.1 h), fun h => h2 (b2.1 h)⟩ hK with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fun h' => h.1 (b1.2 h'), fun h' => h.2 (b2.2 h')⟩)))
