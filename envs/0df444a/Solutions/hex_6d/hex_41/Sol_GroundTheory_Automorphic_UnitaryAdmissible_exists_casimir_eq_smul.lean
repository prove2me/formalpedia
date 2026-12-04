-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryAdmissible.exists_casimir_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:08:29.610424+00:00
-- url     : https://prove2.me/submissions/d8ea1bd4-3540-4b37-9ee6-c49ad429bbbf

import Mathlib
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_09.hex_d9.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspScalar
import Theorems.hex_08.hex_1b.Thm_GroundTheory_Automorphic_UnitaryAdmissible_archTraceForm_AdLie
import Theorems.hex_b9.hex_43.Thm_GroundTheory_Automorphic_UnitaryAdmissible_exists_uActionCusp_eq_smul
import Theorems.hex_fb.hex_01.Thm_GroundTheory_Automorphic_UnitaryAdmissible_casimirOp_gkModuleCusp
import Theorems.hex_c3.hex_b2.Thm_GroundTheory_Automorphic_AutomorphicForm_archTraceForm_lie
import Theorems.hex_0b.hex_63.Thm_GroundTheory_Automorphic_AutomorphicForm_archTraceForm_symm
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_7e.hex_cb.Thm_GroundTheory_Automorphic_casimir_mem_center
import Theorems.hex_59.hex_33.Thm_P2M_GroundTheory_Automorphic_UnitaryAdmissible___mul_casimirOp_200d28e5190a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open AutomorphicForm Module Set
attribute [local instance 100] LieRing.ofAssociativeRing
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (U : Submodule ℂ (cuspForms K n))
  (hρ : ∀ X, ∀ φ ∈ U, (gkModuleCusp K n).ρ X φ ∈ U) (hσ : ∀ k, ∀ φ ∈ U, (gkModuleCusp K n).σ k φ ∈ U)
  (hτ : ∀ g, ∀ φ ∈ U, finRepCusp K n g φ ∈ U)
namespace GroundTheory.Automorphic.UnitaryAdmissible
theorem _root_.solution (hirr : (cuspSubmodule K n U hρ hσ hτ).IsIrreducible) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℝ (isExpLieAlgebra K n).lieSubalgebra) (ε : ι → ℝ)
    (hε : ∀ i, ε i * ε i = 1)
    (horth : ∀ i j, archTraceForm K n (b i) (b j) = if i = j then ε i else 0) :
    ∃ c : ℂ, ∀ φ ∈ U, uActionCusp K n (casimir b ε) φ = c • φ := by
  refine exists_uActionCusp_eq_smul U hρ hσ hτ hirr _
    (casimir_mem_center hε horth archTraceForm_symm archTraceForm_lie) fun k φ => ?_
  have := σ_mul_casimirOp (gkModuleCusp K n) hε horth archTraceForm_symm
    (fun k X Y => archTraceForm_AdLie (k : archGroup K n) X Y) k
  rw [casimirOp_gkModuleCusp] at this
  exact congrArg (fun f : Module.End ℂ (cuspForms K n) => f φ) this
end GroundTheory.Automorphic.UnitaryAdmissible
