-- Prove2me | solution 2 for GlobalTheory.Mem.Per.isHalfPt_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:08:28.102571+00:00
-- url     : https://prove2.me/submissions/7cdc71ae-fcfd-4d1d-a1a7-c15bd486a648

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_ae.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHalfPtIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric NumberField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Per
variable {R : Ranks} (H : Host R) {LL : Type} [Field LL] [NumberField LL]
theorem solution (D : D7) (Λ : AddSubgroup ℂ) (t : ℂ) : IsHalfPt D.host.d Λ t ↔ GL3Theta.IsTwoTorsionPointUnkilled D Λ t := by 
  exact Iff.rfl
