-- Prove2me | solution 1 for GlobalTheory.RowAtSelf.rowCondition_two_selfConjugate_of_nonDegenerate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:42:16.658283+00:00
-- url     : https://prove2.me/submissions/903a3b5c-a5de-47bf-b46f-7b3b4e2b9fd1

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Definitions.hex_c1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointLieProjectorsSelfConjugatePlaceStatement
import Definitions.hex_25.hex_31.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateFormalBiextensionSquareStatement
import Definitions.hex_d7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RawChartTangentMaximalIdealOfNonDegenerateStatement
import Definitions.hex_90.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RowConditionTwoSelfConjugateOfNonDegenerate
import Theorems.hex_ff.hex_c8.Thm_GlobalTheory_RowLawSquare_rlaw_rawSelf
import Theorems.hex_a6.hex_dc.Thm_GlobalTheory_T_hasGaugeAdjointLieProjectors_selfConjugatePlace
import Theorems.hex_4a.hex_52.Thm_GlobalTheory_T_nonDegenerate_formalBiextension_square
import Theorems.hex_1d.hex_2e.Thm_GlobalTheory_T_rawChart_tangent_maximalIdeal_of_nonDegenerate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.RowAtSelf
namespace GlobalTheory.RowAtSelf
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (O : Type) [CommRing O] [StarRing O] (dd : ℕ) (Y : FBChart C V O dd) (d : ℕ) [NeZero d] (I0 : Type) [Fintype I0] (p : SelfData Y d I0), NDG Y → ∀ Hc : ∀ g, (Y.rawSelf p).CartHyp V g, RawChart.RankMaximalCondition Hc :=
  fun C _ _ V O _ _ dd Y d _ I0 _ p h Hc =>
    GlobalTheory.T.rawChart_tangent_maximalIdeal_of_nonDegenerate C V d _ _ (Y.rawSelf p) (GlobalTheory.RowLawSquare.rlaw_rawSelf C V O dd Y d I0 p)
      (GlobalTheory.T.hasGaugeAdjointLieProjectors_selfConjugatePlace C V O dd Y d I0 p) (GlobalTheory.T.nonDegenerate_formalBiextension_square C V O dd Y d I0 p h) Hc
end GlobalTheory.RowAtSelf
