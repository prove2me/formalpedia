-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.aPlus_eq_originBig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:12:07.694226+00:00
-- url     : https://prove2.me/submissions/41d33219-b900-46ec-8761-20696a775a24

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas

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
theorem _root_.solution (j : ℕ) (z : RPl N.R) (i : ℕ) :
    ((N.aPlus j z i : ℚ) : ℝ) =
      Formalism.DivisionValues.originBig N.R.k N.R.m N.R.t j (N.w j z) ((N.sigPar z i : ℚ) : ℝ) ((i : ℝ) + 1) := by
  have hk := N.R.m_add_three_le_k
  have hnV : (N.R.nV : ℚ) = N.R.k + N.R.m - 1 + N.R.t := by
    unfold Formalism.BasicNotions.Ranks.nV Formalism.BasicNotions.Ranks.r
    rw [Nat.cast_add, Nat.cast_sub (show 1 ≤ N.R.k + N.R.m by omega)]
    push_cast
    ring
  unfold NumDatum.aPlus Formalism.DivisionValues.originBig NumDatum.w
  rw [hnV]
  push_cast
  ring
end Formalism.L2.DIV.NumDatum
