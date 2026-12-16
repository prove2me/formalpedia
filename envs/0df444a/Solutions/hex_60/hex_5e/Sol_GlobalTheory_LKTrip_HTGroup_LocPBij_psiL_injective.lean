-- Prove2me | solution 1 for GlobalTheory.LKTrip.HTGroup.LocPBij.psiL_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:04:04.194991+00:00
-- url     : https://prove2.me/submissions/e84d6d3b-0127-494a-894a-0fff4ed47e6e

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMapInjectivity
import Definitions.hex_e7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgEquivExtendingPadicAlgCl
import Definitions.hex_ba.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicPointsSimilitudeGLProductBijective
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_13.hex_73.Thm_GlobalTheory_HTGroupLocInj_locW_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKTrip
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LKTrip GlobalTheory.LKTrip.HTGroup GlobalTheory.LKTrip.HTGroup.LocPBij
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)
namespace GlobalTheory.LKTrip.HTGroup.LocPBij
theorem _root_.solution : Function.Injective (psiL G) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  exact GlobalTheory.HTGroupLocInj.locW_inj G x (fun i => congrFun (congrArg Prod.fst hx) i)
    (fun i => congrFun (congrArg Prod.snd hx) i)
end GlobalTheory.LKTrip.HTGroup.LocPBij
