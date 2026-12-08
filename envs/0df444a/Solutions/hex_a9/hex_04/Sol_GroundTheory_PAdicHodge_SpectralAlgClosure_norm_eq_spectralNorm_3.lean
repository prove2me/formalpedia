-- Prove2me | solution 3 for GroundTheory.PAdicHodge.SpectralAlgClosure.norm_eq_spectralNorm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:09:06.754578+00:00
-- url     : https://prove2.me/submissions/ae67532a-692e-40c1-af05-06e4a995972d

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
  | (try unfold spectralNorm; try unfold SpectralAlgClosure; first | rfl | ring | abel | norm_num | simp_all | grind)
