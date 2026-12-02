-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.isZFinite_of_mem_archKSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:30.497903+00:00
-- url     : https://prove2.me/submissions/1973e0ee-51d0-4192-bd54-b1551ae17566

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_8e.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwineAlt
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul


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
theorem _root_.solution (hZ : IsZFinite φ) {ψ : archSmooth K n}
    (hψ : ψ ∈ archKSpan φ) : IsZFinite ψ := by
  refine Submodule.span_induction (p := fun ψ _ => IsZFinite ψ) ?_ ?_ ?_ ?_ hψ
  · rintro _ ⟨k, rfl⟩
    exact hZ.map_rtInf _
  · exact isZFinite_zero
  · intro x y _ _ hx hy; exact hx.add hy
  · intro c x _ hx; exact hx.smul c
end GroundTheory.Automorphic.AutomorphicForm
