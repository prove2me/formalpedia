-- Prove2me | solution 2 for GlobalTheory.cochainCyclesIsoKer_hom_subtype
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:19:35.531478+00:00
-- url     : https://prove2.me/submissions/f710c912-cf7c-4c31-84c4-5ed50bcae5e6

import Mathlib
import Definitions.hex_59.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsIsoTermComparisonRestrictScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
universe v v' u u'
open GlobalTheory
variable {ι : Type} [LinearOrder ι] {R : Type u} [Ring R]
theorem solution (K : CochainComplex (ModuleCat.{v} R) ℕ) (p : ℕ)
    (f : K.X p →ₗ[R] K.X (p + 1)) (hf : K.d p (p + 1) = ModuleCat.ofHom f) :
    (cochainCyclesIsoKer K p f hf).hom ≫ ModuleCat.ofHom (LinearMap.ker f).subtype =
      K.iCycles p := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
