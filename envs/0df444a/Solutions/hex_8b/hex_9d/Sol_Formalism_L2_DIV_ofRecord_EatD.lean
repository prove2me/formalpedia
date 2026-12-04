-- Prove2me | solution 1 for Formalism.L2.DIV.ofRecord_EatD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:21:39.310396+00:00
-- url     : https://prove2.me/submissions/1e2e5552-8e77-4330-b7ca-9a138087bcc4

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_75.hex_77.Thm_Formalism_L2_DIV_ofRecord_FRamD
import Theorems.hex_49.hex_83.Thm_Formalism_L2_DIV_ofRecord_ctD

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
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
variable {p : ℕ} (hh : Formalism.MainNotions.G.hP D p = (ofRecord D L Del h0).hP p)
omit hh
namespace Formalism.L2.DIV
theorem _root_.solution (hDel : D.s.Del = (Del : ℚ)) {j : ℕ} (hj : 1 ≤ j) :
    (ofRecord D L Del h0).EatD (codeOf D L Del h0) (codeOf_nonempty D L Del h0) j = EatD D j := by
  unfold NumDatum.EatD EatD
  rw [ofRecord_FRamD D L Del h0 hj]
  congr 2
  rw [Finset.sup'_image]
  refine Finset.sup'_congr _ rfl (fun u _ => ?_)
  show (((∑ t : HH D, (ofRecord D L Del h0).ctD (letterOf D L Del h0 u) j t : ℚ)) : ℝ) = ∑ t : HH D, ctD D u j t
  rw [Rat.cast_sum]
  exact Finset.sum_congr rfl (fun t _ => ofRecord_ctD D L Del h0 hDel u j t)
end Formalism.L2.DIV
