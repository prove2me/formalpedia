-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.iterate_phiPlus_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T23:45:18.959283+00:00
-- url     : https://prove2.me/submissions/d1587efe-badb-4997-9fb4-f4127bfe4fa2

import Mathlib
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants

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
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField F p]
variable {ε : PreTilt (normInteger F) p} (hε : PreTilt.untilt ε = 1)
namespace GroundTheory.PAdicHodge.ACris
private theorem p2mOriginalCandidate (n k : ℕ) (z : BCrisPlus F p) :
    (phiPlus F p)^[n] (z ^ k) = ((phiPlus F p)^[n] z) ^ k :=
  iterate_map_pow _ _ _ _

private abbrev p2mClaim.{p2mu_1} : Prop := type_of% (@p2mOriginalCandidate.{p2mu_1})
theorem _root_.solution.{p2mu_1} : p2mClaim.{p2mu_1} := @p2mOriginalCandidate.{p2mu_1}

end GroundTheory.PAdicHodge.ACris
