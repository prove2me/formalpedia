-- Prove2me | solution 1 for FiniteGraphFreeGroup.proved_graph_fundamental_group_free_rank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:02:02.584606+00:00
-- url     : https://prove2.me/submissions/263ded23-9b2a-42d5-aeff-c3ef1a6b8cd4

import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Theorems.hex_ae.hex_29.Thm_FiniteGraphFreeGroup_graphGeneratorSet_card

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open FiniteGraphFreeGroup
variable {V : Type u} [Quiver.{u} V]
namespace FiniteGraphFreeGroup
theorem _root_.solution {V : Type u} [Quiver.{u} V]
    [Fintype V] [FiniteQuiver V] [WeaklyConnected V] (root : V) :
    Nonempty (graphFundamentalGroup root ≃*
      FreeGroup (Fin (edgeCount (V := V) + 1 - vertexCount (V := V)))) := by
  classical
  let B : FreeGroupBasis (graphGeneratorSet root) (graphFundamentalGroup root) := by
    letI : Arborescence (graphTree root) :=
      @geodesicArborescence
        (Symmetrify (IsFreeGroupoid.Generators (Quiver.FreeGroupoid V)))
        (Quiver.symmetrifyQuiver (IsFreeGroupoid.Generators (Quiver.FreeGroupoid V)))
        ((Quiver.FreeGroupoid.of V).obj root)
        (rootedConnectedFree root)
    simpa [graphGeneratorSet] using! (spanningTreeBasis (graphTree root))
  have hcard := graphGeneratorSet_card root
  let eX : graphGeneratorSet root ≃
      Fin (edgeCount (V := V) + 1 - vertexCount (V := V)) :=
    hcard ▸ Fintype.equivFin (graphGeneratorSet root)
  exact ⟨(B.reindex eX).repr⟩
end FiniteGraphFreeGroup
