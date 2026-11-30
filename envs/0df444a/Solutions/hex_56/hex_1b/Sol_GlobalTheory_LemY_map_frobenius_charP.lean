-- Prove2me | solution 1 for GlobalTheory.LemY.map_frobenius_charP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:35:37.052811+00:00
-- url     : https://prove2.me/submissions/91044be4-6653-409a-a2de-096c55059a80

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_8e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierSystemIntegralStatement
import Definitions.hex_30.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFrobeniusCharP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.LemY
namespace GlobalTheory.LemY
theorem _root_.solution (p : ℕ) [Fact p.Prime] {S K : Type} [CommRing S] [CommRing K] [CharP S p] [CharP K p]
    (f : S →+* K) (x : WittVector p S) :
    WittVector.map f (WittVector.frobenius x) = WittVector.frobenius (WittVector.map f x) := by
  ext n
  simp [WittVector.coeff_frobenius_charP, WittVector.map_coeff, map_pow]
end GlobalTheory.LemY
