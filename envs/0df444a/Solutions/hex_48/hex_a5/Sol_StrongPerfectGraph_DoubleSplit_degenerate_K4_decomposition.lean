-- Prove2me | solution 1 for StrongPerfectGraph.DoubleSplit.degenerate_K4_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:34.29816+00:00
-- url     : https://prove2.me/submissions/bdd20a90-7522-4b3a-b6eb-9fa0f8167c4c

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Theorems.hex_5c.hex_de.Thm_SPGT_S9_no_K4_enlargement
import Theorems.hex_fd.hex_b6.Thm_SPGT_S9_maximal_striation_exists
import Theorems.hex_49.hex_7f.Thm_SPGT_S9_striation_decomposition
import Theorems.hex_91.hex_fa.Thm_SPGT_S9_double_split_compl
import Theorems.hex_79.hex_40.Thm_SPGT_S9_bsp_compl
import Theorems.hex_55.hex_96.Thm_StrongPerfectGraph_LineGraph_overshadowed_enlargement_or_balanced_skew_partition

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph StrongPerfectGraph.DoubleSplit

theorem S9_top_threeConn : IsThreeConnected (⊤ : SimpleGraph (Fin 4)) := by
  refine ⟨by simp, fun S hS => ?_⟩
  have hne : (Sᶜ : Set (Fin 4)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    subst h
    rw [Set.ncard_univ] at hS
    simp at hS
  obtain ⟨x, hx⟩ := hne
  have : Nonempty (Sᶜ : Set (Fin 4)) := ⟨⟨x, hx⟩⟩
  refine ⟨fun u v => ?_⟩
  by_cases huv : u = v
  · subst huv; rfl
  · exact SimpleGraph.Adj.reachable (by simpa [SimpleGraph.comap_adj] using huv)

theorem S9_berge_compl {V : Type*} (G : SimpleGraph V) (h : IsBerge G) : IsBerge Gᶜ := by
  refine ⟨h.2, ?_⟩
  rw [compl_compl]; exact h.1

theorem S9_nondeg_appears {V : Type*} (G : SimpleGraph V)
    (h : HasNondegenerateEnlargementAppearance (⊤ : SimpleGraph (Fin 4)) G) :
    EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G := by
  obtain ⟨m, J', hJ', n, H, h1, h2, -, h4⟩ := h
  exact ⟨m, J', hJ', n, H, h1, h2, h4⟩

theorem S9_noov {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : IsBerge G)
    (hE : ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G)
    (hB : ¬ AdmitsBalancedSkewPartition G) :
    ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G := by
  rintro ⟨n, H, hsub, hbip, e, hov⟩
  rcases overshadowed_enlargement_or_balanced_skew_partition G hG _ S9_top_threeConn H hsub hbip e hov with h | h
  · exact hE (S9_nondeg_appears G h)
  · exact hB h

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : StrongPerfectGraph.Main.IsBerge G)
    (hdeg : ¬ StrongPerfectGraph.LineGraph.HasNondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasNondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hK33 : IsEmpty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ↪g G)) :
    StrongPerfectGraph.Main.IsDoubleSplit G ∨ StrongPerfectGraph.Main.AdmitsBalancedSkewPartition G ∨
      StrongPerfectGraph.Main.IsProperTwoJoin G ∨ StrongPerfectGraph.Main.IsProperTwoJoin Gᶜ ∨
      (¬ StrongPerfectGraph.LineGraph.Appears (⊤ : SimpleGraph (Fin 4)) G ∧ ¬ StrongPerfectGraph.LineGraph.Appears (⊤ : SimpleGraph (Fin 4)) Gᶜ) := by
  have hE := SPGT.S9.no_K4_enlargement G hdeg.1 hdeg.2 hK33
  by_cases hB : AdmitsBalancedSkewPartition G
  · exact Or.inr (Or.inl hB)
  have hB' : ¬ AdmitsBalancedSkewPartition Gᶜ := fun h => hB (SPGT.S9.bsp_compl G h)
  have hGc := S9_berge_compl G hG
  have hO1 := S9_noov G hG hE.1 hB
  have hO2 := S9_noov Gᶜ hGc hE.2 hB'
  by_cases hA : Appears (⊤ : SimpleGraph (Fin 4)) G
  · obtain ⟨L, hL⟩ := SPGT.S9.maximal_striation_exists G hG hA hdeg.1
    rcases SPGT.S9.striation_decomposition G hG hE ⟨hO1, hO2⟩ L hL with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  by_cases hA' : Appears (⊤ : SimpleGraph (Fin 4)) Gᶜ
  · obtain ⟨L, hL⟩ := SPGT.S9.maximal_striation_exists Gᶜ hGc hA' hdeg.2
    have hE' : ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ ∧
        ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜᶜ := by
      rw [compl_compl]; exact ⟨hE.2, hE.1⟩
    have hO' : ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ ∧
        ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜᶜ := by
      rw [compl_compl]; exact ⟨hO2, hO1⟩
    rcases SPGT.S9.striation_decomposition Gᶜ hGc hE' hO' L hL with h | h | h | h
    · exact Or.inl (SPGT.S9.double_split_compl G h)
    · exact Or.inr (Or.inl (SPGT.S9.bsp_compl G h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rw [compl_compl] at h; exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hA, hA'⟩)))
