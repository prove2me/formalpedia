-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.P_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:37:11.426438+00:00
-- url     : https://prove2.me/submissions/ced0432f-2613-47ea-a1d0-0f2799f2a9ea

import Definitions.hex_e4.hex_59.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_NilpotentSubgroupRepresentation
import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_b1.hex_ad.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_SecondOrderExpAtInfinitePlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory NumberField Topology
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows
variable (I : AutInst)
namespace CompanionTheory.D.gk.RF
theorem _root_.solution (v : InfinitePlace I.F) : IsUnit (I.P v).det := (Matrix.isUnit_iff_isUnit_det _).1 (I.P_unit v)
end CompanionTheory.D.gk.RF
