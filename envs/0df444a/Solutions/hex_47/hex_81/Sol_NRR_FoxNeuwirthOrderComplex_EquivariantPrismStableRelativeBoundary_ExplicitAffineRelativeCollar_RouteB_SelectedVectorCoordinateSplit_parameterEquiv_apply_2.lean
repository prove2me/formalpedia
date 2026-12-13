-- Prove2me | solution 2 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.SelectedVectorCoordinateSplit.parameterEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:16.434486+00:00
-- url     : https://prove2.me/submissions/f68b9391-a608-4509-8153-856c1f9356d4

import Definitions.hex_ba.hex_64.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBVectorFiberElimination
import Mathlib
import Definitions.hex_57.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBCoordinateSplit
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open MeasureTheory
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open Parameters
open RelativeGenericity
open EquivariantPrismGenericPerturbation
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
attribute [instance]
  SelectedVectorCoordinateSplit.instFintypeRest
  SelectedVectorCoordinateSplit.instDecidableEqRest
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.SelectedVectorCoordinateSplit
theorem solution
    (S : SelectedVectorCoordinateSplit hp C)
    (x : MovableParameterSpace hp C) :
    parameterEquiv (hp := hp) (C := C) S x = split (hp := hp) (C := C) S x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
