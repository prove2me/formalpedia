-- Prove2me | solution 1 for GlobalTheory.DI.latSec_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:43:44.40335+00:00
-- url     : https://prove2.me/submissions/0a200d40-0af4-4c42-a31f-05e1a6c1d837

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_28.hex_d3.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_SplittingLocalIntegralityStatement
import Definitions.hex_fc.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtDAlgebraMapPowCharMul
import Definitions.hex_fa.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsGamma
import Definitions.hex_76.hex_87.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_FrobLiftPsiNatCastMul
import Definitions.hex_a9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHOfIsFrob
import Definitions.hex_28.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedFrobLogForm
import Definitions.hex_f7.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanFormsEqBotOfLtCard
import Definitions.hex_b3.hex_38.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ExteriorDerivativeIsDifferential
import Definitions.hex_36.hex_b7.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_LogFormsGeneratedDlog
import Definitions.hex_dd.hex_e1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_RegularFunctionsPthPowerTwist
import Definitions.hex_f1.hex_4c.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CechLogFormsFrobeniusLift
import Theorems.hex_ea.hex_07.Thm_GlobalTheory_DI_mem_latSec_iff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.DI GlobalTheory.LogDR GlobalTheory.LogPair GlobalTheory.Cartier ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DI
namespace GlobalTheory.DI
theorem _root_.solution {X : Scheme.{0}} {V : Type} [AddCommGroup V] (M : X → AddSubgroup V) {U U' : X.Opens}
    (h : U' ≤ U) : latSec M U ≤ latSec M U' := fun v hv =>
  (mem_latSec_iff M U' v).2 fun y hy => (mem_latSec_iff M U v).1 hv y (h hy)
end GlobalTheory.DI
