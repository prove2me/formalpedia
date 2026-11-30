-- Prove2me | solution 1 for GlobalTheory.TwistGoodCompare.sameBelow_of_liesUnder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:33:14.713152+00:00
-- url     : https://prove2.me/submissions/ca7659e9-6a76-4a99-ba54-8d765e5122cc

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems
import Definitions.hex_fb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationComapLtOne
import Definitions.hex_9b.hex_0b.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_NotGoodOfNoData
import Definitions.hex_69.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsThreePrimesOneModLeRpow
import Theorems.hex_f8.hex_9c.Thm_GlobalTheory_TwistGoodCompare_mem_below
import Theorems.hex_aa.hex_60.Thm_GlobalTheory_TwistGoodCompare_nonneg_of_below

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
theorem _root_.solution {i : D.ntw.Tw} {w w' : D.what₂.places.Pl} (h : LiesUnder D i w)
    (h' : LiesUnder D i w') : SameBelow D w w' := by
  have e : below w = below w' := by
    ext x
    rw [mem_below, mem_below, ← h x, ← h' x]
  exact fun x => ⟨nonneg_of_below e x, nonneg_of_below e.symm x⟩
end GlobalTheory.TwistGoodCompare
