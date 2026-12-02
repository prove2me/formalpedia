-- Prove2me | solution 1 for SquareMaximality.Dual.twoForestResistance_antitone_embedding_components
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:29:30.054182+00:00
-- url     : https://prove2.me/submissions/1c6d1001-249b-4aa7-9843-2c213577ed79

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
import Theorems.hex_5e.hex_3c.Thm_SquareMaximality_Dual_twoForestCofactorInput_of_matrixTree
import Theorems.hex_64.hex_e4.Thm_SquareMaximality_Dual_twoForestResistance_antitone_embedding
import Theorems.hex_28.hex_7f.Thm_SquareMaximality_Dual_reachableComponentGraph_connected
import Theorems.hex_9c.hex_7a.Thm_SquareMaximality_Dual_twoForestResistance_eq_reachableComponent

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u
namespace SquareMaximality.Dual
theorem _root_.solution
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : InjectiveGraphHom G H)
    (a b : V) (hab : a ≠ b)
    (hGReach : G.Reachable a b)
    (hHReach : H.Reachable (e.toEmbedding a) (e.toEmbedding b))
    (hGnotadj : ¬G.Adj a b)
    (hHnotadj : ¬H.Adj (e.toEmbedding a) (e.toEmbedding b)) :
    twoForestResistance H (e.toEmbedding a) (e.toEmbedding b) ≤
      twoForestResistance G a b := by
  classical
  let aG : ReachableVertex G a := ⟨a, SimpleGraph.Reachable.refl a⟩
  let bG : ReachableVertex G a := ⟨b, hGReach⟩
  let aH : ReachableVertex H (e.toEmbedding a) :=
    ⟨e.toEmbedding a, SimpleGraph.Reachable.refl _⟩
  let bH : ReachableVertex H (e.toEmbedding a) :=
    ⟨e.toEmbedding b, hHReach⟩
  let ec := e.restrictReachableComponents a
  have habG : aG ≠ bG := fun h ↦ hab (congrArg Subtype.val h)
  have hGnotadj' : ¬(reachableComponentGraph G a).Adj aG bG := hGnotadj
  have hHnotadj' : ¬(reachableComponentGraph H (e.toEmbedding a)).Adj
      aH bH := hHnotadj
  calc
    twoForestResistance H (e.toEmbedding a) (e.toEmbedding b) =
        twoForestResistance (reachableComponentGraph H (e.toEmbedding a))
          aH bH := twoForestResistance_eq_reachableComponent H
            (e.toEmbedding a) (e.toEmbedding b) hHReach
    _ = twoForestResistance (reachableComponentGraph H (e.toEmbedding a))
          (ec.toEmbedding aG) (ec.toEmbedding bG) := rfl
    _ ≤ twoForestResistance (reachableComponentGraph G a) aG bG :=
      twoForestResistance_antitone_embedding
        (twoForestCofactorInput_of_matrixTree hMatrixTree)
        ec (reachableComponentGraph_connected G a)
        (reachableComponentGraph_connected H (e.toEmbedding a))
        aG bG habG hGnotadj' hHnotadj'
    _ = twoForestResistance G a b :=
      (twoForestResistance_eq_reachableComponent G a b hGReach).symm
end SquareMaximality.Dual
