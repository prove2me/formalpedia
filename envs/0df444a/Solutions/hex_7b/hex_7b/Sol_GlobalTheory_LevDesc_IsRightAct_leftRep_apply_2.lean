-- Prove2me | solution 2 for GlobalTheory.LevDesc.IsRightAct.leftRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:36:15.040018+00:00
-- url     : https://prove2.me/submissions/c8a9f12d-60c3-468b-b9c9-e7f455e8aada

import Mathlib
import Definitions.hex_99.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRightActFunPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevDesc
variable {G K R : Type} [Group G] [Field K] [CommRing R] [Algebra K R]
variable (st : G → R →ₐ[K] R)
theorem solution {st : G → R →ₐ[K] R} (hs : IsRightAct st) (g : G) (x : R) :
    hs.leftRep g x = st g⁻¹ x := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
