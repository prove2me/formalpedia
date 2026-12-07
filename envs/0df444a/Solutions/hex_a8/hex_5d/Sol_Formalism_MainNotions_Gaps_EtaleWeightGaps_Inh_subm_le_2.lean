-- Prove2me | solution 2 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.subm_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:50:15.302832+00:00
-- url     : https://prove2.me/submissions/dcb66a52-b7b8-4278-8364-1739254fdd51

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
theorem solution {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Subsingleton M] (N N' : Submodule R M) : N ≤ N' := by 
  first | exact le_rfl | exact bot_le | exact le_top | simp
