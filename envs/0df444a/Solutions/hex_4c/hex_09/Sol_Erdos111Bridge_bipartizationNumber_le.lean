-- Prove2me | solution 1 for Erdos111Bridge.bipartizationNumber_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:01:50.37092+00:00
-- url     : https://prove2.me/submissions/1be14d3e-1613-47da-81d6-5a7f2414a746

import Mathlib
import Definitions.hex_f8.hex_44.Def_E111_Bridge

universe u

section
open Filter Cardinal SimpleGraph Set
open scoped Cardinal


namespace FC

end FC

namespace Plasma

end Plasma

namespace Erdos111Bridge

open Plasma FC

variable {V : Type*} {G : SimpleGraph V}

/-- The empty graph is bipartite. -/
theorem bot_isBipartite {W : Type*} : (⊥ : SimpleGraph W).IsBipartite :=
  ⟨Coloring.mk (fun _ => 0) (by simp)⟩

/-- The infimum defining `bipartiteDistance` is attained. -/
theorem exists_bipartiteDistance {W : Type*} (G' : SimpleGraph W) :
    ∃ H : SimpleGraph W, H ≤ G' ∧ H.IsBipartite ∧
      Set.ncard (G'.edgeSet \ H.edgeSet) = bipartiteDistance G' :=
  Nat.sInf_mem (s := {k : ℕ | ∃ H : SimpleGraph W, H ≤ G' ∧ H.IsBipartite ∧
    Set.ncard (G'.edgeSet \ H.edgeSet) = k}) ⟨_, ⊥, bot_le, bot_isBipartite, rfl⟩

end Erdos111Bridge

namespace Erdos111Bridge

open Plasma FC

end Erdos111Bridge
end

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Erdos111Bridge
open Plasma FC
variable {V : Type*} {G : SimpleGraph V}
theorem solution (H : G.Subgraph) (hfin : H.verts.Finite) :
    bipartizationNumber H ≤ bipartiteDistance (G.induce H.verts) := by
  have : Finite H.verts := hfin.to_subtype
  obtain ⟨H', hH'le, hH'bip, hcard⟩ := exists_bipartiteDistance (G.induce H.verts)
  set Δ := (G.induce H.verts).edgeSet \ H'.edgeSet
  let D : Set (Sym2 V) := (Sym2.map Subtype.val '' Δ) ∩ H.edgeSet
  have hΔfin : Δ.Finite := Set.toFinite _
  have hD : D.ncard ≤ Δ.ncard :=
    (Set.ncard_le_ncard Set.inter_subset_left (hΔfin.image _)).trans (Set.ncard_image_le hΔfin)
  have hbip : (H.deleteEdges D).coe.IsBipartite := by
    refine Colorable.mono_left ?_ hH'bip
    intro a b hab
    simp only [Subgraph.coe_adj, Subgraph.deleteEdges_adj] at hab
    obtain ⟨hHab, hnot⟩ := hab
    by_contra hH'ab
    apply hnot
    refine ⟨⟨s(a, b), ?_, rfl⟩, hHab⟩
    refine ⟨?_, hH'ab⟩
    exact (G.induce H.verts).mem_edgeSet.2 (H.adj_sub hHab)
  calc bipartizationNumber H ≤ D.ncard :=
        Nat.sInf_le ⟨D, Set.inter_subset_right, rfl, hbip⟩
    _ ≤ Δ.ncard := hD
    _ = bipartiteDistance (G.induce H.verts) := hcard
