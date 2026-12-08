-- Prove2me | solution 3 for GlobalTheory.Mem.SRe.reS_cdScale
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:34:01.448265+00:00
-- url     : https://prove2.me/submissions/d271b6c0-f7da-4b39-b3d3-a726fe4531df

import Mathlib
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_a1.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RefilledStagesRecord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
variable (D : D7) (Z : SNew D)
theorem solution : (reS D Z).s.cdScale = D.s.cdScale := by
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
  | (try unfold reS; try unfold s.cdScale; try unfold D.s.cdScale; first | rfl | ring | abel | norm_num | simp_all | grind)
