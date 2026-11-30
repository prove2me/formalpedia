-- Prove2me | solution 1 for StrongPerfectGraph.DoubleSplit.knot_attachments
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:38:32.128222+00:00
-- url     : https://prove2.me/submissions/eccdf5bc-68a5-4d6a-88fc-01c9fdf2a9f2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_64.hex_1b.Def_StrongPerfectGraph_DoubleSplit_IsKnot
import Definitions.hex_f0.hex_4a.Def_StrongPerfectGraph_DoubleSplit_KnotOutcomes
import Theorems.hex_64.hex_5b.Thm_StrongPerfectGraph_DoubleSplit_knot_odd_lengths
import Theorems.hex_d0.hex_d0.Thm_SPGT_S9C_knot_short_antipaths
import Theorems.hex_a3.hex_8f.Thm_SPGT_S9C_knot_nonmajor
import Theorems.hex_bc.hex_ac.Thm_SPGT_S9C_knot_major_unsaturated
import Theorems.hex_d5.hex_51.Thm_SPGT_S9C_knot_major_saturated

open StrongPerfectGraph.DoubleSplit

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G) (P₁ P₂ Q₁ Q₂ : List V) (hK : IsKnot G P₁ P₂ Q₁ Q₂)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (F : Set V) (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F) (hFdisj : Disjoint F (knotVerts P₁ P₂ Q₁ Q₂))
    (hFnl : ¬ IsLocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G (knotVerts P₁ P₂ Q₁ Q₂) F)) :
    (∃ f ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ G.Adj f v}) ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome2 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome3 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome4 G A B C D F) P₁ P₂ Q₁ Q₂ := by
  have h91 := knot_odd_lengths G hG P₁ P₂ Q₁ Q₂ hK
  by_cases hQ : Q₁.length = 2 ∧ Q₂.length = 2
  · exact SPGT.S9C.knot_short_antipaths G hG P₁ P₂ Q₁ Q₂ hK hEnl hOv F hFconn hFdisj hFnl hQ
  have hP : P₁.length = 2 ∧ P₂.length = 2 := by
    rcases h91.2 with h | h
    · omega
    · exact absurd (by omega) hQ
  by_contra hcon
  have k2 := SPGT.S9C.knot_nonmajor G hG P₁ P₂ Q₁ Q₂ hK hEnl hOv F hFconn hFdisj hFnl hP hQ
  have k3 := SPGT.S9C.knot_major_unsaturated G hG P₁ P₂ Q₁ Q₂ hK hEnl hOv F hFconn hFdisj hFnl hP hQ
  have k4 := SPGT.S9C.knot_major_saturated G hG P₁ P₂ Q₁ Q₂ hK hEnl hOv F hFconn hFdisj hFnl hP hQ
  exact hcon (k3 (fun f hf => Classical.byContradiction (fun h => hcon (k2 ⟨f, hf, h⟩)))
    (fun h => hcon (k4 h)))
