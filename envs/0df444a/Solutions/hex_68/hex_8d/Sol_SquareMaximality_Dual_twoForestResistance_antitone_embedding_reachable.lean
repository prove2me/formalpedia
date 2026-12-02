-- Prove2me | solution 1 for SquareMaximality.Dual.twoForestResistance_antitone_embedding_reachable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:29:24.132301+00:00
-- url     : https://prove2.me/submissions/f52a108e-9d82-4a8e-8d61-bf29db805bb4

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
    (e : InjectiveGraphHom G H) (hH : H.Connected)
    (a b : V) (hab : a ≠ b) (habReach : G.Reachable a b)
    (hGnotadj : ¬G.Adj a b)
    (hHnotadj : ¬H.Adj (e.toEmbedding a) (e.toEmbedding b)) :
    twoForestResistance H (e.toEmbedding a) (e.toEmbedding b) ≤
      twoForestResistance G a b := by
  classical
  let a' : ReachableVertex G a :=
    ⟨a, SimpleGraph.Reachable.refl a⟩
  let b' : ReachableVertex G a := ⟨b, habReach⟩
  let ec := e.restrictReachableComponent a
  have hab' : a' ≠ b' := by
    intro h
    exact hab (congrArg Subtype.val h)
  have hnotadj' : ¬(reachableComponentGraph G a).Adj a' b' := by
    exact hGnotadj
  calc
    twoForestResistance H (e.toEmbedding a) (e.toEmbedding b) =
        twoForestResistance H (ec.toEmbedding a') (ec.toEmbedding b') := rfl
    _ ≤ twoForestResistance (reachableComponentGraph G a) a' b' :=
      twoForestResistance_antitone_embedding
        (twoForestCofactorInput_of_matrixTree hMatrixTree)
        ec (reachableComponentGraph_connected G a) hH
        a' b' hab' hnotadj' hHnotadj
    _ = twoForestResistance G a b :=
      (twoForestResistance_eq_reachableComponent G a b habReach).symm
end SquareMaximality.Dual
