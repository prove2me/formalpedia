-- Prove2me | solution 1 for SquareMaximality.Dual.simpleGraphOn_ambientBlockOfFaceStarTree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:59:12.973154+00:00
-- url     : https://prove2.me/submissions/709c5c1d-6608-4762-a3fa-61e2d4783be3

import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_cf.hex_ae.Def_SquareMaximality_Dual_RectangleTransferCurrent
import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
namespace SquareMaximality.Dual
theorem _root_.solution
    {R S : ℕ} {A : Finset Point}
    {i : Fin (Boundary.canonicalInteriorCount R S A)}
    (T : InteriorFaceStarTree R S A i) :
    (rectangleDual (R + 1) (S + 1)).simpleGraphOn
        (ambientBlockOfFaceStarTree T :
          Set (RectangleEdge (R + 1) (S + 1))) =
      T.1.map (boundedDualCoreToDualVertex
        (canonicalInteriorPrimal R S A i)) := by
  let G := rectangleDual (R + 1) (S + 1)
  let emb := boundedDualCoreToDualVertex
    (canonicalInteriorPrimal R S A i)
  ext u v
  constructor
  · rintro ⟨huv, e, he, hlink⟩
    obtain ⟨p, rfl⟩ := (mem_ambientBlockOfFaceStarTree T e).mp he
    induction hp : p.1 using Sym2.inductionOn with
    | _ a b =>
        have hab : T.1.Adj a b := by
          rw [← SimpleGraph.mem_edgeSet, ← hp]
          exact p.2
        have hpairs : s(emb a, emb b) = s(u, v) := by
          rw [← hlink, ambientLabelOfFaceStarEdge_ends T p, hp,
            Sym2.map_mk]
        rcases Sym2.eq_iff.mp hpairs with h | h
        · exact ⟨huv, a, b, hab, h.1, h.2⟩
        · exact ⟨huv, b, a, hab.symm, h.2, h.1⟩
  · rintro ⟨huv, a, b, hab, ha, hb⟩
    let p : T.1.edgeSet := ⟨s(a, b), hab⟩
    refine ⟨huv, ambientLabelOfFaceStarEdge T p, ?_, ?_⟩
    · exact (mem_ambientBlockOfFaceStarTree T _).mpr ⟨p, rfl⟩
    · change (rectangleDual (R + 1) (S + 1)).ends
          (ambientLabelOfFaceStarEdge T p) = s(u, v)
      rw [ambientLabelOfFaceStarEdge_ends T p]
      change s(emb a, emb b) = s(u, v)
      rw [ha, hb]
end SquareMaximality.Dual
