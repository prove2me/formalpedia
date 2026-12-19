-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.of_eq_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T23:39:27.052899+00:00
-- url     : https://prove2.me/submissions/707808d8-0f09-486b-a811-6a7a35f2c648

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed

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
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
variable [CharZero K]
omit [CharZero K]
namespace GroundTheory.PAdicHodge.ACris
private theorem p2mOriginalCandidate (t : ACrisZero K p) :
    _root_.AdicCompletion.of (Ideal.span {(p : ACrisZero K p)}) (ACrisZero K p) t =
      algebraMap (ACrisZero K p) (ACris K p) t :=
  rfl

private abbrev p2mClaim.{p2mu_1} : Prop := type_of% (@p2mOriginalCandidate.{p2mu_1})
theorem _root_.solution.{p2mu_1} : p2mClaim.{p2mu_1} := @p2mOriginalCandidate.{p2mu_1}

end GroundTheory.PAdicHodge.ACris
