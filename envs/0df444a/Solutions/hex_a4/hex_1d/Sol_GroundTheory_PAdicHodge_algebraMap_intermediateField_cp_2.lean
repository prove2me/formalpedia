-- Prove2me | solution 2 for GroundTheory.PAdicHodge.algebraMap_intermediateField_cp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:33:06.452832+00:00
-- url     : https://prove2.me/submissions/cc43690a-3203-4fb6-800b-118141364967

import Mathlib
import Definitions.hex_e1.hex_ec.Def_GroundTheory_PAdicHodge_GaloisOnCp
import Definitions.hex_fd.hex_39.Def_GroundTheory_PAdicHodge_TateCpTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open UniformSpace
variable {p : ℕ} [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
theorem solution (k : K) :
    algebraMap K ℂ_[p] k = ((k : PadicAlgCl p) : ℂ_[p]) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
