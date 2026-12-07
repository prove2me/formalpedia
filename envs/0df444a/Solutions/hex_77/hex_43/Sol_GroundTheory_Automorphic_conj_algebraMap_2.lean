-- Prove2me | solution 2 for GroundTheory.Automorphic.conj_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:30:16.086696+00:00
-- url     : https://prove2.me/submissions/2243c1aa-a1d6-43d0-a285-ace97cbdc393

import Mathlib
import Definitions.hex_2f.hex_b6.Def_GroundTheory_AutomorphicForms_QuadraticConj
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
variable (F E : Type*) [Field F] [CommRing E] [Algebra F E]
variable {F E}
variable [Algebra.IsQuadraticExtension F E]
theorem solution (c : F) : conj F E (algebraMap F E c) = algebraMap F E c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
