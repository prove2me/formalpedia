-- Prove2me | solution 1 for GlobalTheory.RecT.good_nu_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:52:14.411462+00:00
-- url     : https://prove2.me/submissions/5218f02a-b4cb-403d-9809-2bb866a238d0

import Mathlib
import Definitions.hex_42.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RecTExists
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_d2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodToralTwistStable
import Theorems.hex_53.hex_ca.Thm_GlobalTheory_RecT_good_tw_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open GlobalTheory GlobalTheory.RecT
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.RecT
theorem _root_.solution (x : IrrGL k) (s : ℂ) : Good (x.nu s) ↔ Good x := good_tw_iff x _ _
end GlobalTheory.RecT
