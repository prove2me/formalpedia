-- Prove2me | solution 2 for GlobalTheory.Mem.SRe.reS_cdScale
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:09.745812+00:00
-- url     : https://prove2.me/submissions/a99ab5a5-7406-42aa-ba33-785131395659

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
