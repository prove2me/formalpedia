-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.selectedIncidenceMinor_det_mem_sign
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:02:07.84618+00:00
-- url     : https://prove2.me/submissions/ed9bf51a-02d3-468a-919f-32c9666f374f

import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Definitions.hex_7f.hex_6c.Def_SquareMaximality_Inputs_MatrixTreeProof
import Theorems.hex_4f.hex_5b.Thm_SquareMaximality_Multigraph_LabeledMultigraph_kirchhoffIncidence_isTotallyUnimodular

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
open scoped BigOperators Matrix Polynomial
noncomputable section
universe uV uE
variable {V : Type uV} {E : Type uE} [DecidableEq V]
    (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.matrixTreeProofDecidableEqE
attribute [local instance 100] SquareMaximality.Multigraph.LabeledMultigraph.matrixTreeProofDecidable
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution [Fintype V]
    (root : V) (F : Finset E) (hcard : F.card + 1 = Fintype.card V) :
    (G.selectedIncidenceMinor root F hcard).det ∈ Set.range SignType.cast := by
  have hTU := G.kirchhoffIncidence_isTotallyUnimodular
  rw [Matrix.isTotallyUnimodular_iff_fintype] at hTU
  exact hTU (AwayFrom root)
    Subtype.val (fun i => (G.awayEquivSelectedEdge root F hcard i).1)
end SquareMaximality.Multigraph.LabeledMultigraph
