-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.inv_p_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:12:12.951284+00:00
-- url     : https://prove2.me/submissions/9f75ac05-aadb-4167-9a03-ef154265c38d

import Mathlib
import Definitions.hex_d0.hex_e1.Def_GroundTheory_PAdicHodge_BCrisNewtonSlope
import Definitions.hex_62.hex_0f.Def_GroundTheory_PAdicHodge_BCrisNewtonDom
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_68.hex_d7.Def_GroundTheory_PAdicHodge_BCrisNewtonValue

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
open GroundTheory.PAdicHodge.ACris
open _root_.WittVector Laurent Polynomial WittTilt
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.out.pos)
end GroundTheory.PAdicHodge.ACris
