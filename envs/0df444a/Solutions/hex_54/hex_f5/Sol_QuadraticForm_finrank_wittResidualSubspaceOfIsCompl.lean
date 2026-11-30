-- Prove2me | solution 1 for QuadraticForm.finrank_wittResidualSubspaceOfIsCompl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:57:25.878815+00:00
-- url     : https://prove2.me/submissions/03d91bec-3e29-4e54-b0a7-a3e0063ec706

import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
import Definitions.hex_2d.hex_ba.Def_Spinor_WittDecomp
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot



set_option autoImplicit false
open QuadraticForm
open Classical
set_option linter.unusedSectionVars false
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W U : Submodule K V}
namespace QuadraticForm
theorem _root_.solution
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W) (hWU : IsCompl W U) :
    Module.finrank K (wittResidualSubspaceOfIsCompl (K := K) Q W U) =
      Module.finrank K V - 2 * Module.finrank K W := by
  let α := associatedComplementToDual (K := K) Q W U
  have hsurj : Function.Surjective α :=
    associatedComplementToDual_surjective (Q := Q) hQ hW hWU
  have hdimα := LinearMap.finrank_range_add_finrank_ker α
  have hsum : Module.finrank K W + Module.finrank K U = Module.finrank K V :=
    Submodule.finrank_add_eq_of_isCompl hWU
  have hdimα' : Module.finrank K (LinearMap.ker α) =
      Module.finrank K V - 2 * Module.finrank K W := by
    rw [LinearMap.range_eq_top.2 hsurj] at hdimα
    simp [Subspace.dual_finrank_eq] at hdimα
    omega
  exact hdimα'
end QuadraticForm
