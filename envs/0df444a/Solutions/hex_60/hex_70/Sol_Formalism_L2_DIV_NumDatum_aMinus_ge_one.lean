-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.aMinus_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:12:07.002742+00:00
-- url     : https://prove2.me/submissions/ae6cd268-bc3a-47cd-ac6d-1ee5d8eb191a

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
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
theorem _root_.solution (j : ℕ) (h1 : 1 ≤ j) (z : RPl N.R) (c : ℕ) (hc : c < (N.R.sigW j).2) : 1 ≤ N.aMinus j z c := by
  induction c with
  | zero => exact N.aMinus_zero j h1 z (by omega)
  | succ c ih => exact le_trans (ih (by omega)) (N.aMinus_step j z c hc)
end Formalism.L2.DIV.NumDatum
