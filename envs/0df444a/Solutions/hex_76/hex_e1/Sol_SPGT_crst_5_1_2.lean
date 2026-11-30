-- Prove2me | solution 2 for SPGT.crst_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:10:20.500154+00:00
-- url     : https://prove2.me/submissions/775513ef-3420-47a1-a00a-78c7a7ca3d1b

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Theorems.hex_05.hex_62.Thm_SPGT_S58_threeConn_K4_K33
import Theorems.hex_4d.hex_10.Thm_SPGT_S58_appearance_of_nondeg_K4
import Theorems.hex_55.hex_23.Thm_SPGT_S58_lineGraph_of_covering
import Theorems.hex_d4.hex_59.Thm_SPGT_S58_appearance_edge_le
import Theorems.hex_96.hex_68.Thm_SPGT_S58_enlargement_edge_lt
import Theorems.hex_12.hex_20.Thm_SPGT_S58_crst_5_4b

open StrongPerfectGraph.Main SPGT

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hA : AppearsK4Nondegenerate G) :
    IsLineGraphOfBipartite G ∨ IsProperTwoJoin G ∨ AdmitsBalancedSkewPartition G := by
  classical
  let P : ℕ → Prop := fun k => ∃ (m : ℕ) (J : SimpleGraph (Fin m)) (R : Fin m → Fin m → List V),
    IsThreeConn J ∧ IsAppearance J G R ∧ ¬ IsDegenerateApp J R ∧ J.edgeSet.ncard = k
  have hP4 : P (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard := by
    obtain ⟨R, hR, hnd⟩ := SPGT.S58.appearance_of_nondeg_K4 G hA
    exact ⟨4, ⊤, R, SPGT.S58.threeConn_K4_K33.1, hR, hnd, rfl⟩
  have hbound : ∀ k, P k → k ≤ Fintype.card V := by
    rintro k ⟨m, J, R, -, hR, -, rfl⟩
    exact SPGT.S58.appearance_edge_le J G R hR
  set k := Nat.findGreatest P (Fintype.card V) with hk
  have hPk : P k := Nat.findGreatest_spec (hbound _ hP4) hP4
  obtain ⟨m, J, R, hJ, hR, hnd, hcard⟩ := hPk
  have hnoE : ¬ EnlargementAppearsNondeg J G := by
    rintro ⟨m', J', R', hE, hR', hnd'⟩
    have hlt := SPGT.S58.enlargement_edge_lt J J' hE
    have hP' : P J'.edgeSet.ncard := ⟨m', J', R', hE.1, hR', hnd', rfl⟩
    have hle : J'.edgeSet.ncard ≤ k := Nat.le_findGreatest (hbound _ hP') hP'
    omega
  rcases SPGT.S58.crst_5_4b G hG J hJ hnoE R hR (fun h => absurd h hnd) with h | h | h
  · exact Or.inl (SPGT.S58.lineGraph_of_covering J G R hR h)
  · exact Or.inr (Or.inl h.2)
  · exact Or.inr (Or.inr h)
