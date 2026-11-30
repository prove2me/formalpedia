-- Prove2me | solution 1 for SPGT.S58.crst_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:17:34.978129+00:00
-- url     : https://prove2.me/submissions/a820f79d-edd9-44d3-aa01-71f480739fd7

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Definitions.hex_92.hex_70.Def_SPGT_S58a
import Theorems.hex_39.hex_b2.Thm_SPGT_S58a_k4sub_bridge
import Theorems.hex_a1.hex_6e.Thm_SPGT_S58a_exists_k4sub
import Theorems.hex_23.hex_1a.Thm_SPGT_S58a_degenerate_case

open SPGT StrongPerfectGraph.Main SPGT.S58a

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (J : SimpleGraph W) (hJ : IsThreeConn J) (G : SimpleGraph V)
    (R : W → W → List V) (hR : IsAppearance J G R) :
    IsK33App J R ∨ IsK4Graph J ∨ AppearsK4Nondegenerate G := by
  obtain ⟨φ, T, hK⟩ := exists_k4sub J hJ
  have hR' := hR
  obtain ⟨h1, -, -, -, col, hcol⟩ := hR'
  have hℓ : IsBipWeight J (fun x y => (R x y).length) := by
    refine ⟨fun u v huv => ⟨?_, ?_⟩, col, hcol⟩
    · exact List.length_pos_iff.mpr (h1 u v huv).1.1
    · show (R v u).length = (R u v).length
      rw [(h1 u v huv).2, List.length_reverse]
  by_cases hdeg : IsDegenK4Sub (fun x y => (R x y).length) T
  · rcases degenerate_case J hJ _ hℓ φ T hK hdeg with h | h | ⟨φ', T', hK', hnd⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (k4sub_bridge J G R hR φ' T' hK' hnd))
  · exact Or.inr (Or.inr (k4sub_bridge J G R hR φ T hK hdeg))
