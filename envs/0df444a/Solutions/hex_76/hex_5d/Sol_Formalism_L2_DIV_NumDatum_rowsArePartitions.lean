-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.rowsArePartitions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:23:30.74642+00:00
-- url     : https://prove2.me/submissions/a11fcd9a-9572-4af9-92de-56679f2175ae

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_f8.hex_08.Thm_Formalism_L2_DIV_NumDatum_aPlus_step
import Theorems.hex_7c.hex_12.Thm_Formalism_L2_DIV_NumDatum_aPlus_last
import Theorems.hex_d4.hex_07.Thm_Formalism_L2_DIV_NumDatum_aMinus_step
import Theorems.hex_21.hex_bb.Thm_Formalism_L2_DIV_NumDatum_aMinus_zero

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
open Formalism.L2.DIV.NumDatum
variable (N : NumDatum)
namespace Formalism.L2.DIV.NumDatum
theorem _root_.solution : RowsArePartitions :=
  fun N j h1 h2 z => ⟨fun i hi => N.aPlus_step j h2 z i hi, N.aPlus_last j h1 h2 z,
    fun c hc => N.aMinus_step j z c hc, fun hq => N.aMinus_zero j h1 z hq⟩
end Formalism.L2.DIV.NumDatum
