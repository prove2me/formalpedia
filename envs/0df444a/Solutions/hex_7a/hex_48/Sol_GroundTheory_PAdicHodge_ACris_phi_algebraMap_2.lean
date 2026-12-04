-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.phi_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:16:18.394936+00:00
-- url     : https://prove2.me/submissions/56b14015-3da5-43eb-a2be-76a9d347154a

import Mathlib
import Definitions.hex_63.hex_d7.Def_GroundTheory_PAdicHodge_AInfXi
import Definitions.hex_9a.hex_c1.Def_GroundTheory_PAdicHodge_ThetaPlus
import Definitions.hex_9f.hex_e1.Def_GroundTheory_PAdicHodge_FactorizationFactorialLe
import Theorems.hex_9b.hex_a7.Thm_GroundTheory_PAdicHodge_ACris_phiZero_algebraMap
import Theorems.hex_ee.hex_75.Thm_GroundTheory_PAdicHodge_ACris_phi_of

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
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (x : AInf K p) :
    phi K p (algebraMap (AInf K p) (ACris K p) x) = algebraMap (AInf K p) (ACris K p) (φ x) := by
  rw [AdicCompletion.algebraMap_apply, phi_of, phiZero_algebraMap, AdicCompletion.algebraMap_apply]
end GroundTheory.PAdicHodge.ACris
