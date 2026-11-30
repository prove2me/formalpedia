-- Prove2me | solution 1 for GlobalTheory.GenusTwoPureComparison.Cmp.eqv_spInc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:37:29.187134+00:00
-- url     : https://prove2.me/submissions/4528f9eb-3997-4735-8409-b3bc048cef7e

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_05.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueFieldOfAic
import Theorems.hex_3f.hex_0a.Thm_GlobalTheory_GenusTwoPureComparison_Cmp_sh_of_aic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenusTwoPureComparison GlobalTheory.GenusTwoPureComparison.Cmp
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
variable {T : Type} [CommRing T] [IsDomain T] [IsLocalRing T]
namespace GlobalTheory.GenusTwoPureComparison.Cmp
theorem _root_.solution (hE2 : E2) (hT : AIC T) (q : ℕ) (hq : IsUnit (q : T)) {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of T)) [IsProper p] (i : ℤ) : Eqv (ZMod q) (sch.map (spInc p)) (tw q i) :=
  hE2 q T (sh_of_aic hT) hq p i
end GlobalTheory.GenusTwoPureComparison.Cmp
