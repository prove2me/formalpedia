-- Prove2me | solution 2 for GlobalTheory.LKCount.LeftCosets.smul_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:15:11.057046+00:00
-- url     : https://prove2.me/submissions/36a91b3b-79a4-4508-9fd2-74c11b7d41ea

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_11.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabEqStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKCount
open GlobalTheory.LKCount.LeftCosets
variable {Γ G : Type} [Group Γ] [Group G] (ι : Γ →* G) (K : Subgroup G)
variable {ι K}
theorem solution (η : Γ) (x : G) : η • mk ι K x = mk ι K (ι η * x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
