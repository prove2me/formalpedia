-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.isEdgeForest_of_simpleGraphOn_isAcyclic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:59:08.224151+00:00
-- url     : https://prove2.me/submissions/f77bc3aa-6805-4209-9245-7d254a75e64f

import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_cf.hex_ae.Def_SquareMaximality_Dual_RectangleTransferCurrent
import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Multigraph SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} [Fintype V] [Fintype E]
variable (G : LabeledMultigraph V E)
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution
    (hG : G.Connected) {F : Finset E}
    (hloop : ∀ e ∈ F, ¬G.IsLoop e)
    (hends : ∀ e ∈ F, ∀ d ∈ F, G.ends e = G.ends d → e = d)
    (hacyc : (G.simpleGraphOn (F : Set E)).IsAcyclic) :
    G.IsEdgeForest F := by
  classical
  let K := G.simpleGraphOn (F : Set E)
  let T := G.spanningForestSubgraph F
  have hTK : T ≤ K := G.spanningForestSubgraph_le F
  have hTacyc : T.IsAcyclic := G.spanningForestSubgraph_isAcyclic F
  have hTreach : T.Reachable = K.Reachable :=
    G.spanningForestSubgraph_reachable_eq F
  have hTmax : Maximal (fun H ↦ H ≤ K ∧ H.IsAcyclic) T :=
    (K.maximal_isAcyclic_iff_reachable_eq hTK hTacyc).mpr hTreach
  have hTKeq : T = K :=
    le_antisymm hTK (hTmax.le_of_ge ⟨le_rfl, hacyc⟩ hTK)
  have hlabels : G.spanningForestLabels F = F := by
    apply Finset.Subset.antisymm (G.spanningForestLabels_subset F)
    intro e heF
    induction heEnds : G.ends e using Sym2.inductionOn with
    | _ u v =>
        have huv : u ≠ v := by
          intro huv
          apply hloop e heF
          change (G.ends e).IsDiag
          rw [heEnds, huv]
          exact Sym2.diag_isDiag _
        have hKuv : K.Adj u v := ⟨huv, e, heF, heEnds⟩
        have hTuv : T.Adj u v := by rw [hTKeq]; exact hKuv
        let p : T.edgeSet := ⟨s(u, v), hTuv⟩
        have hchosenMem : G.spanningForestLabel F p ∈ F :=
          G.spanningForestLabel_mem F p
        have hchosenEnds : G.ends (G.spanningForestLabel F p) = G.ends e := by
          rw [G.spanningForestLabel_ends F p, heEnds]
        have hchosenEq : G.spanningForestLabel F p = e :=
          hends _ hchosenMem e heF hchosenEnds
        exact (G.mem_spanningForestLabels F e).mpr ⟨p, hchosenEq⟩
  rw [← hlabels]
  exact G.spanningForestLabels_isEdgeForest hG F
end SquareMaximality.Multigraph.LabeledMultigraph
