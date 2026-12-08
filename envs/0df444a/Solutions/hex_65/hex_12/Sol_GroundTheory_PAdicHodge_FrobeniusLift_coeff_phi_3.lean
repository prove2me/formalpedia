-- Prove2me | solution 3 for GroundTheory.PAdicHodge.FrobeniusLift.coeff_phi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:07:27.015107+00:00
-- url     : https://prove2.me/submissions/b043c614-cd3a-4a64-8091-bde90817afce

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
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
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.FrobeniusLift
variable {F : FrobeniusLift K}
variable {ρ : ℝ}
theorem solution (f : Robba K) : (F.phi f).coeff = F.phiSeq f.coeff := by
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
  | (try unfold F.phi; try unfold coeff; try unfold F.phiSeq; first | rfl | ring | abel | norm_num | simp_all | grind)
