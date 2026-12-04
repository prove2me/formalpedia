-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.iotaQ_algebraMap_acrisZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:09:06.338724+00:00
-- url     : https://prove2.me/submissions/a4619fb8-3f96-47cb-92c9-04a03e506997

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Theorems.hex_d8.hex_8d.Thm_GroundTheory_PAdicHodge_ACris_iotaQ_of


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
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift ACris PhiGamma IsPerfectoidField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
variable {ρ : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution (n : ℕ) (y : ACrisZero ℂ_[p] p) :
    ACris.iotaQ ℂ_[p] p n (algebraMap (ACrisZero ℂ_[p] p) (ACris ℂ_[p] p) y) =
      Ideal.Quotient.mk _ (y : 𝔸) := by
  rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, iotaQ_of]
end GroundTheory.PAdicHodge.WABridge
