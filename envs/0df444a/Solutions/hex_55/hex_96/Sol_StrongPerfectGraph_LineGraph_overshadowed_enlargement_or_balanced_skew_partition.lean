-- Prove2me | solution 1 for StrongPerfectGraph.LineGraph.overshadowed_enlargement_or_balanced_skew_partition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:37.226134+00:00
-- url     : https://prove2.me/submissions/943ec23c-430a-48a7-a201-20013452745b

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Theorems.hex_8a.hex_5f.Thm_SPGT_S58_crst_7_5
import Theorems.hex_2c.hex_3c.Thm_SPGT_S58q_overshadowed_rungs
import Theorems.hex_ce.hex_f4.Thm_SPGT_S58q_nondeg_enlargement_bridge

open StrongPerfectGraph.LineGraph

theorem S58q_threeConn {W : Type*} [Fintype W] (J : SimpleGraph W)
    (hJ : StrongPerfectGraph.LineGraph.IsThreeConnected J) : SPGT.IsThreeConn J := by
  obtain ⟨hc, hconn⟩ := hJ
  refine ⟨by rw [Nat.card_eq_fintype_card] at hc; omega, fun S hS2 => hconn _ ?_⟩
  rwa [Set.ncard_coe_finset]

theorem solution {V W U : Type*}
    [Fintype V] [Fintype W] [Fintype U]
    (G : SimpleGraph V) (hG : StrongPerfectGraph.Main.IsBerge G) (J : SimpleGraph W) (hJ : IsThreeConnected J)
    (H : SimpleGraph U) (hsub : IsSubdivision J H) (hbip : H.IsBipartite)
    (e : H.lineGraph ↪g G) (hov : IsOvershadowed H G e) :
    HasNondegenerateEnlargementAppearance J G ∨ StrongPerfectGraph.Main.AdmitsBalancedSkewPartition G := by
  classical
  obtain ⟨R, hR, hO⟩ := SPGT.S58q.overshadowed_rungs G J hJ H hsub hbip e hov
  rcases SPGT.S58.crst_7_5 G hG J (S58q_threeConn J hJ) R hR hO with h | h
  · exact Or.inl (SPGT.S58q.nondeg_enlargement_bridge J G h)
  · exact Or.inr h
