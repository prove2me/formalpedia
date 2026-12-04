-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.pow_rpow_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:12:10.837394+00:00
-- url     : https://prove2.me/submissions/c9a2c28d-2992-44f1-bec5-8e940521e368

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
theorem _root_.solution {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (s : ℝ) : (x ^ n) ^ s = (x ^ s) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm, Real.rpow_mul hx, Real.rpow_natCast]
end GroundTheory.PAdicHodge.ACris
