-- Prove2me | solution 2 for GroundTheory.Automorphic.HermitianForm.inKernel_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:06:04.937037+00:00
-- url     : https://prove2.me/submissions/871eefdd-2883-4e3d-a7f1-50ac7238dea8

import Mathlib
import Definitions.hex_fd.hex_7b.Def_GroundTheory_AutomorphicForms_StableConjTorus
import Definitions.hex_c2.hex_f5.Def_GroundTheory_AutomorphicForms_StableConjInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Module
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
open GroundTheory.Automorphic.HermitianForm
variable (h : HermitianForm F E V)
variable (γ : h.unitaryGroup) [Fact (IsRegularSemisimple (γ : V ≃ₗ[E] V))]
theorem solution (c : h.selfAdjointTorus γ) :
    h.InKernel γ (QuotientGroup.mk c) ↔ Isometric (h.twistOf γ c) h := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
