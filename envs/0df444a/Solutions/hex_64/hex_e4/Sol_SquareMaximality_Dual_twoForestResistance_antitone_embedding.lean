-- Prove2me | solution 1 for SquareMaximality.Dual.twoForestResistance_antitone_embedding
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:26:45.088466+00:00
-- url     : https://prove2.me/submissions/3fe728dc-cc42-47dd-8d7c-74cbd8b07a9b

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
import Theorems.hex_1d.hex_43.Thm_SquareMaximality_Dual_InjectiveGraphHom_objective_le_pullback
import Theorems.hex_56.hex_d5.Thm_SquareMaximality_Dual_dirichletObjective_le_twoForestResistance
import Theorems.hex_02.hex_fb.Thm_SquareMaximality_Dual_dirichletObjective_effectivePotential

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u
namespace SquareMaximality.Dual
theorem _root_.solution
    (hCofactor : TwoForestCofactorInput)
    {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : InjectiveGraphHom G H) (hG : G.Connected) (hH : H.Connected)
    (a b : V) (hab : a ≠ b) (hGnotadj : ¬G.Adj a b)
    (hHnotadj : ¬H.Adj (e.toEmbedding a) (e.toEmbedding b)) :
    twoForestResistance H (e.toEmbedding a) (e.toEmbedding b) ≤
      twoForestResistance G a b := by
  have habH : e.toEmbedding a ≠ e.toEmbedding b :=
    fun h ↦ hab (e.toEmbedding.injective h)
  let f := effectivePotential H (e.toEmbedding a) (e.toEmbedding b) habH
  calc
    twoForestResistance H (e.toEmbedding a) (e.toEmbedding b) =
        dirichletObjective H (e.toEmbedding a) (e.toEmbedding b) f :=
      (dirichletObjective_effectivePotential hCofactor H hH
        (e.toEmbedding a) (e.toEmbedding b) habH hHnotadj).symm
    _ ≤ dirichletObjective G a b (e.pullback f) :=
      e.objective_le_pullback a b f
    _ ≤ twoForestResistance G a b :=
      dirichletObjective_le_twoForestResistance
        hCofactor G hG a b hab hGnotadj _
end SquareMaximality.Dual
