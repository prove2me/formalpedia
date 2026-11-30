-- Prove2me | solution 1 for GlobalTheory.DualWeyl.Repro.exists_repr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:40:16.909981+00:00
-- url     : https://prove2.me/submissions/e9745483-115f-4eef-8c85-bb4249690f00

import Mathlib
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylEqEvalAtOneSmulExtremalOfRowWeight
import Definitions.hex_65.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylExtremalReproducingNormSqOne
import Theorems.hex_59.hex_52.Thm_GlobalTheory_DualWeyl_inner_toSpace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DualWeyl MvPolynomial NumberField MeasureTheory
open scoped Matrix ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.DualWeyl GlobalTheory.DualWeyl.Repro
variable {N : ℕ} {la : Fin N → ℕ}
namespace GlobalTheory.DualWeyl.Repro
theorem _root_.solution (la : Fin N → ℕ) :
    ∃ k : nabla la ℂ, ∀ f : nabla la ℂ, form la f.1 k.1 = evalAt 1 f.1 := by
  have : CompleteSpace (Space la) := FiniteDimensional.complete ℂ _
  refine ⟨(toSpace la).symm ((InnerProductSpace.toDual ℂ (Space la)).symm
    (LinearMap.toContinuousLinearMap (evSpace la 1))), fun f => ?_⟩
  rw [← inner_toSpace, LinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
  rfl
end GlobalTheory.DualWeyl.Repro
