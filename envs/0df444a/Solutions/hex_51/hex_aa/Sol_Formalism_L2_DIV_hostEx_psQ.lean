-- Prove2me | solution 1 for Formalism.L2.DIV.hostEx_psQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:48:02.453721+00:00
-- url     : https://prove2.me/submissions/1206198b-8135-46d0-8b20-71b5ce4c1d8c

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_3a.hex_fd.Thm_Formalism_HC_D7_psQ
import Theorems.hex_0b.hex_2c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_h_injective_ac6f7ae456b6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
open Formalism.MainNotions.G
namespace Formalism.L2.DIV
theorem _root_.solution : hostEx.toHostRaw.PsQ :=
  @Formalism.HC.D7.psQ Examples₂.R0.toFrame Examples₂.exampleRanks_h_injective 11 7 hostHypEx le_rfl layerEx.choose layerEx.choose_spec.choose
    layerEx.choose_spec.choose_spec.choose _ _ _
    layerEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
end Formalism.L2.DIV
