-- Prove2me | solution 2 for GroundTheory.Automorphic.PeterssonComplement.mem_orthIn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:43:20.231361+00:00
-- url     : https://prove2.me/submissions/768ed8f4-db36-41ff-bb5f-aa42c8413d76

import Mathlib
import Definitions.hex_5f.hex_86.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_PeterssonComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.PeterssonComplement
open Polynomial
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ι : V →ₗ[ℂ] H)
variable {ι}
theorem solution {U : Submodule ℂ V} {v : V} :
    v ∈ orthIn ι U ↔ ∀ u ∈ U, inner ℂ (ι u) (ι v) = 0 := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
