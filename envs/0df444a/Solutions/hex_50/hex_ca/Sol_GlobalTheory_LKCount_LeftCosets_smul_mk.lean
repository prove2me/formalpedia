-- Prove2me | solution 1 for GlobalTheory.LKCount.LeftCosets.smul_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:45:44.192128+00:00
-- url     : https://prove2.me/submissions/e6771638-1633-4913-b1fa-e124b00df5e5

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
namespace GlobalTheory.LKCount.LeftCosets
theorem _root_.solution (η : Γ) (x : G) : η • mk ι K x = mk ι K (ι η * x) := rfl
end GlobalTheory.LKCount.LeftCosets
