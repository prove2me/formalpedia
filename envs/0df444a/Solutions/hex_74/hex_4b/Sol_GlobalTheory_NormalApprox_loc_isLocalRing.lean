-- Prove2me | solution 1 for GlobalTheory.NormalApprox.loc_isLocalRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:10:14.218902+00:00
-- url     : https://prove2.me/submissions/826a5f31-e4b5-401d-8b21-dd261e4195a5

import Mathlib
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
import Theorems.hex_ad.hex_a1.Thm_GlobalTheory_NormalApprox_isUnit_of_isUnit_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.NormalApprox
variable {T : Type} [CommRing T] [IsDomain T]
namespace GlobalTheory.NormalApprox
theorem _root_.solution [IsLocalRing T] (S : Finset T) : IsLocalRing (loc S) := by
  refine IsLocalRing.of_nonunits_add fun a b ha hb hab => ?_
  have ha' : (a : T) ∈ maximalIdeal T := fun h => ha (isUnit_of_isUnit_coe S a h)
  have hb' : (b : T) ∈ maximalIdeal T := fun h => hb (isUnit_of_isUnit_coe S b h)
  have : ((a + b : loc S) : T) ∈ maximalIdeal T := by
    rw [Subring.coe_add]; exact add_mem ha' hb'
  exact this (hab.map (loc S).subtype)
end GlobalTheory.NormalApprox
