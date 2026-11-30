-- Prove2me | solution 1 for GlobalTheory.TwistGoodCompare.val_eq_zero_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:53:44.764575+00:00
-- url     : https://prove2.me/submissions/0978a622-3857-4187-b426-7dbb28b9551f

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems
import Definitions.hex_fb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationComapLtOne
import Definitions.hex_9b.hex_0b.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_NotGoodOfNoData
import Definitions.hex_69.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsThreePrimesOneModLeRpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.GoodPairSystems (TwDatum Twisted SameBelow SamePair LiesUnder TwistedPlaceSettings namedPrimes expDat GoodDatum GoodSystem
  recorded ExistsChoice WithToricIntegralityConstant FamTwGood TwGoodClosed)
open GlobalTheory GlobalTheory.TwistGoodCompare
variable {D : D7}
namespace GlobalTheory.TwistGoodCompare
theorem _root_.solution (w : D.what₂.places.Pl) {x : 𝓞 ↥D.LL0} (hx : x ∉ (below w).asIdeal) :
    D.what₂.places.val w ((x : ↥D.LL0) : D.what₂.LL) = 0 :=
  le_antisymm (not_lt.1 hx) (val_int_nonneg w (isIntegral_coe x))
end GlobalTheory.TwistGoodCompare
