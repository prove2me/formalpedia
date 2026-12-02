-- Prove2me | solution 1 for SquareMaximality.Dual.rayleighReducedLaplacian_posDef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:22:46.069686+00:00
-- url     : https://prove2.me/submissions/95db6a72-7e8e-44f3-8fc2-0d96cf1f9e7b

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
import Theorems.hex_a1.hex_40.Thm_SquareMaximality_Dual_spanningForestCount_pos

section
set_option autoImplicit false
namespace SquareMaximality
namespace Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u
private theorem rayleighReducedLaplacian_posSemidef
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (root : V) :
    (rayleighReducedLaplacian G root).PosSemidef := by
  classical
  exact (G.posSemidef_lapMatrix ℝ).submatrix Subtype.val
namespace InjectiveGraphHom
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
end InjectiveGraphHom
end Dual
end SquareMaximality
end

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
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (a b : V) (hab : a ≠ b)
    (hnotadj : ¬G.Adj a b) :
    (rayleighReducedLaplacian G b).PosDef := by
  classical
  let L := rayleighReducedLaplacian G b
  have hdet : L.det ≠ 0 := by
    have hcount : 0 < spanningForestCount G := spanningForestCount_pos G
    have hcof : (spanningForestCount G : ℝ) = L.det :=
      (hCofactor G a b hab hnotadj hG).1
    rw [← hcof]
    exact ne_of_gt (by exact_mod_cast hcount)
  exact (rayleighReducedLaplacian_posSemidef G b).posDef_iff_det_ne_zero.mpr hdet
end SquareMaximality.Dual
