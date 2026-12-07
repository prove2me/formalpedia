-- Prove2me | solution 2 for GroundTheory.PAdicHodge.SpectralAlgClosure.norm_eq_spectralNorm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:39:09.515271+00:00
-- url     : https://prove2.me/submissions/32ed2ae0-78b7-4fda-92d1-075c6c80a24f

import Mathlib
import Definitions.hex_6f.hex_53.Def_GroundTheory_PAdicHodge_CompletedAlgClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
variable (K : Type*) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
open GroundTheory.PAdicHodge.SpectralAlgClosure
theorem solution (x : SpectralAlgClosure K) :
    ‖x‖ = spectralNorm K (SpectralAlgClosure K) x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
