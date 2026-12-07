-- Prove2me | solution 3 for GroundTheory.LocalField.spectralNormedField_norm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:43:25.976509+00:00
-- url     : https://prove2.me/submissions/afa7dc12-15a7-4953-8963-64e65aacd31e

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
theorem solution (x : L) :
    letI := normedField K
    letI := spectralNormedField K L
    ‖x‖ = spectralNorm K L x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
