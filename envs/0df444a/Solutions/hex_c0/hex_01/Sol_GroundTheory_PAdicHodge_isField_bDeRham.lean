-- Prove2me | solution 1 for GroundTheory.PAdicHodge.isField_bDeRham
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:39:05.145363+00:00
-- url     : https://prove2.me/submissions/448fa358-b076-42c7-abef-0bc8688b4c4b

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow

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
open Ideal IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge
theorem _root_.solution : IsField 𝔹dR := Field.toIsField _
end GroundTheory.PAdicHodge
