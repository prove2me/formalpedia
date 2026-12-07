-- Prove2me | solution 2 for GroundTheory.LocalField.unitsEquivIntProd_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:37:57.692769+00:00
-- url     : https://prove2.me/submissions/fc795bce-c362-4081-83a0-bf89b562cd15

import Mathlib
import Definitions.hex_de.hex_d3.Def_GroundTheory_LocalFields_UnitsBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open ValuativeRel IsLocalRing
open scoped WithZero
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {K}
theorem solution {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    (p : Multiplicative ℤ × 𝒪[K]ˣ) :
    (unitsEquivIntProd hϖ).symm p = unitsOfIntProd hϖ p := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
