-- Prove2me | solution 2 for GroundTheory.Automorphic.TorusE.ext
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:20:48.829678+00:00
-- url     : https://prove2.me/submissions/2ee30f1c-33ec-467f-8b66-747b5007060e

import Mathlib
import Definitions.hex_58.hex_15.Def_GroundTheory_AutomorphicForms_HermitianOrthogonal
import Definitions.hex_01.hex_86.Def_GroundTheory_AutomorphicForms_StableConjCyclic
import Definitions.hex_fd.hex_7b.Def_GroundTheory_AutomorphicForms_StableConjTorus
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
variable {V : Type*} [AddCommGroup V] [Module E V]
variable [FiniteDimensional E V]
open GroundTheory.Automorphic.TorusE
variable {γ : V ≃ₗ[E] V}
omit [FiniteDimensional E V]
theorem solution {a b : TorusE γ} (hab : a.val = b.val) : a = b := by 
  exact Subtype.ext hab
