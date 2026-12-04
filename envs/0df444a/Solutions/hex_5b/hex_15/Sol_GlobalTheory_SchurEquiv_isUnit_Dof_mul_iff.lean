-- Prove2me | solution 1 for GlobalTheory.SchurEquiv.isUnit_Dof_mul_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:46:01.484598+00:00
-- url     : https://prove2.me/submissions/7232e914-90ca-4865-b8b2-24c3409f445d

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurFunctionWhittakerEquivariant
import Theorems.hex_d6.hex_b7.Thm_GlobalTheory_SchurEquiv_Dof_isUT
import Theorems.hex_10.hex_72.Thm_GlobalTheory_SchurEquiv_Dof_mul
import Theorems.hex_eb.hex_90.Thm_GlobalTheory_SchurEquiv_det_of_isUT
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
open GlobalTheory GlobalTheory.SchurEquiv
open Matrix
variable {R : Type} [CommRing R]
variable {m r : ℕ}
variable {U : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R}
variable (M : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R)
theorem solution (hU : IsUT U) : IsUnit (Dof (U * M)).det ↔ IsUnit (Dof M).det := by
  rw [Dof_mul M hU, det_mul, det_of_isUT (Dof_isUT hU), one_mul]
