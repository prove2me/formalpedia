-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.Covers.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:36:55.824568+00:00
-- url     : https://prove2.me/submissions/db6dbaab-33c8-44e8-9356-d952e871988a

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
namespace Covers
theorem _root_.solution {I : AutInst} {y : I.Ginf} {S : Submodule I.E (Fin I.n → I.E)} {ρ ρ' : ℝ} (h : Covers I y S ρ)
    (hρ : ρ ≤ ρ') : Covers I y S ρ' := fun b hb => by
  obtain ⟨u, h1, h2, h3⟩ := h b hb
  exact ⟨u, h1, h2, h3.trans hρ⟩
end Covers
end CompanionTheory.D.gk.RF
