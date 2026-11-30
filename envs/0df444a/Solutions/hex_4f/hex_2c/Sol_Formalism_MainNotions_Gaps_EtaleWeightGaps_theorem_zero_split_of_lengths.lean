-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.theorem_zero_split_of_lengths
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:01:50.202847+00:00
-- url     : https://prove2.me/submissions/db040cd4-8edb-4ba3-baf9-7345dd187fd4

import Definitions.hex_1f.hex_d5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroSplitOfLocal
import Definitions.hex_a3.hex_56.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalCOfLen
import Definitions.hex_a8.hex_60.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroBundledOfLengths
import Theorems.hex_90.hex_fe.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_localC_of_len
import Theorems.hex_dd.hex_87.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_theorem_zero_split_of_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (hLB : LenBaseAll D B P) (hLP : LenPoleLAll D B P) :
    Conclusion1OfComb (D := D) (B := B) (P := P) := theorem_zero_split_of_local (localC_of_len hLB hLP)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
