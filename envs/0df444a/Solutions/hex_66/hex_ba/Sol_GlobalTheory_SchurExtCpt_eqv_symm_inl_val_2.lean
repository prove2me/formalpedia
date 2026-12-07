-- Prove2me | solution 2 for GlobalTheory.SchurExtCpt.eqv_symm_inl_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:50:04.544646+00:00
-- url     : https://prove2.me/submissions/801564a7-e1b7-4abd-97c8-f132eeb4efd0

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_eb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurFunctionCompactSupportModuloUnipotent
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExtCpt
open Matrix
variable {R : Type} [CommRing R] {m r : ℕ}
theorem solution (a : Fin (m + 1)) : (((eqv m r).symm (Sum.inl a)) : ℕ) = a := by 
  rfl
