-- Prove2me | solution 4 for GroundTheory.LocalField.spectralNormedField_norm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:59:41.590486+00:00
-- url     : https://prove2.me/submissions/eb3c1bd1-f202-4251-8d44-ae705bd7e2a1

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold spectralNormedField; try unfold spectralNorm; first | rfl | ring | abel | norm_num | simp_all | grind)
