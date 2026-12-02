-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.uAction_mem_zkArchSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:36.291244+00:00
-- url     : https://prove2.me/submissions/5fb2646d-6f1c-4e57-8d52-215db749df3c

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_8e.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwineAlt
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
variable (φ : archSmooth K n)
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {z : UEnv K n} (hz : z ∈ (isExpLieAlgebra K n).centerU)
    {ψ : archSmooth K n} (hψ : ψ ∈ archKSpan φ) : uAction z ψ ∈ zkArchSpan φ :=
  Submodule.subset_span ⟨z, hz, ψ, hψ, rfl⟩
end GroundTheory.Automorphic.AutomorphicForm
