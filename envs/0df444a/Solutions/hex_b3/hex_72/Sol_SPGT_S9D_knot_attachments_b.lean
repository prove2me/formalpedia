-- Prove2me | solution 1 for SPGT.S9D.knot_attachments_b
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:40:46.855159+00:00
-- url     : https://prove2.me/submissions/89cc6ab3-213f-4d23-aac3-a2b92eb840bb

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_64.hex_1b.Def_StrongPerfectGraph_DoubleSplit_IsKnot
import Definitions.hex_f0.hex_4a.Def_StrongPerfectGraph_DoubleSplit_KnotOutcomes
import Definitions.hex_7e.hex_93.Def_SPGT_S9D_KnotOutcome4b
import Theorems.hex_64.hex_5b.Thm_StrongPerfectGraph_DoubleSplit_knot_odd_lengths
import Theorems.hex_d0.hex_d0.Thm_SPGT_S9C_knot_short_antipaths
import Theorems.hex_3e.hex_9b.Thm_SPGT_S9D_knot_nonmajor_b
import Theorems.hex_bc.hex_ac.Thm_SPGT_S9C_knot_major_unsaturated
import Theorems.hex_d5.hex_51.Thm_SPGT_S9C_knot_major_saturated

open StrongPerfectGraph.DoubleSplit

theorem S9D_ends_ne {V : Type*} (C : List V) (hnd : C.Nodup) (hl : 2 ≤ C.length) (x y : V)
    (hx : C.head? = some x) (hy : C.getLast? = some y) : y ≠ x := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hy
  intro h
  have := (hnd.getElem_inj_iff).mp ((Option.some.inj hy).trans (h.trans (Option.some.inj hx).symm))
  omega

theorem S9D_o4 {V : Type*} (G : SimpleGraph V) (A B C D : List V) (F : Set V)
    (hnd : C.Nodup) (hl : 2 ≤ C.length) (h : KnotOutcome4 G A B C D F) :
    SPGT.S9D.KnotOutcome4b G A B C D F := by
  obtain ⟨x, y, hx, hy, f, hf, hs, hn⟩ := h
  have hym : y ∈ C := List.mem_of_getLast? hy
  exact ⟨x, hx, f, hf, hs, y, hym, S9D_ends_ne C hnd hl x y hx hy, hn⟩

theorem S9D_bridge {V : Type*} (G : SimpleGraph V) (P₁ P₂ Q₁ Q₂ : List V) (F : Set V)
    (hK : IsKnot G P₁ P₂ Q₁ Q₂)
    (h : (∃ f ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ G.Adj f v}) ∨
      UpToKnotSymmetry (fun A B C D => KnotOutcome2 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
      UpToKnotSymmetry (fun A B C D => KnotOutcome3 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
      UpToKnotSymmetry (fun A B C D => KnotOutcome4 G A B C D F) P₁ P₂ Q₁ Q₂) :
    (∃ f ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ G.Adj f v}) ∨
      UpToKnotSymmetry (fun A B C D => KnotOutcome2 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
      UpToKnotSymmetry (fun A B C D => KnotOutcome3 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
      UpToKnotSymmetry (fun A B C D => SPGT.S9D.KnotOutcome4b G A B C D F) P₁ P₂ Q₁ Q₂ := by
  have n1 : Q₁.Nodup := hK.2.2.1.2.1
  have n2 : Q₂.Nodup := hK.2.2.2.1.2.1
  have l1 : 2 ≤ Q₁.length := hK.2.2.2.2.2.2.2.2.2.1
  have l2 : 2 ≤ Q₂.length := hK.2.2.2.2.2.2.2.2.2.2.1
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr ?_))
    rcases h with h | h | h | h
    · exact Or.inl (S9D_o4 G _ _ _ _ F n1 l1 h)
    · exact Or.inr (Or.inl (S9D_o4 G _ _ _ _ F (List.nodup_reverse.mpr n1) (by simpa using l1) h))
    · exact Or.inr (Or.inr (Or.inl (S9D_o4 G _ _ _ _ F n2 l2 h)))
    · exact Or.inr (Or.inr (Or.inr (S9D_o4 G _ _ _ _ F (List.nodup_reverse.mpr n2) (by simpa using l2) h)))

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G) (P₁ P₂ Q₁ Q₂ : List V) (hK : IsKnot G P₁ P₂ Q₁ Q₂)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (F : Set V) (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F) (hFdisj : Disjoint F (knotVerts P₁ P₂ Q₁ Q₂))
    (hFnl : ¬ IsLocalForKnot G P₁ P₂ Q₁ Q₂ (StrongPerfectGraph.DoubleSplit.attachments G (knotVerts P₁ P₂ Q₁ Q₂) F)) :
    (∃ f ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ G.Adj f v}) ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome2 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome3 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => SPGT.S9D.KnotOutcome4b G A B C D F) P₁ P₂ Q₁ Q₂ := by
  have h91 := knot_odd_lengths G hG P₁ P₂ Q₁ Q₂ hK
  by_cases hQ : Q₁.length = 2 ∧ Q₂.length = 2
  · exact S9D_bridge G P₁ P₂ Q₁ Q₂ F hK
      (SPGT.S9C.knot_short_antipaths G hG P₁ P₂ Q₁ Q₂ hK hEnl hOv F hFconn hFdisj hFnl hQ)
  have hP : P₁.length = 2 ∧ P₂.length = 2 := by
    rcases h91.2 with h | h
    · omega
    · exact absurd (by omega) hQ
  by_contra hcon
  have k2 := SPGT.S9D.knot_nonmajor_b G hG P₁ P₂ Q₁ Q₂ hK hEnl hOv F hFconn hFdisj hFnl hP hQ
  have k3 := SPGT.S9C.knot_major_unsaturated G hG P₁ P₂ Q₁ Q₂ hK hEnl hOv F hFconn hFdisj hFnl hP hQ
  have k4 := SPGT.S9C.knot_major_saturated G hG P₁ P₂ Q₁ Q₂ hK hEnl hOv F hFconn hFdisj hFnl hP hQ
  exact hcon (S9D_bridge G P₁ P₂ Q₁ Q₂ F hK
    (k3 (fun f hf => Classical.byContradiction (fun h => hcon (k2 ⟨f, hf, h⟩)))
      (fun h => hcon (S9D_bridge G P₁ P₂ Q₁ Q₂ F hK (k4 h)))))
