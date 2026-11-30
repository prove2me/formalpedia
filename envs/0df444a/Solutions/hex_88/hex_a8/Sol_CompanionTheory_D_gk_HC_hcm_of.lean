-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.hcm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:29:35.721013+00:00
-- url     : https://prove2.me/submissions/84f7ca6a-7b1e-4e5c-aded-b4c51e103fc6

import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_a7.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_FinalExists
import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
open Formalism.BasicNotions.TH (GrpData URep GKMod)
namespace CompanionTheory.D.gk.HC
theorem _root_.solution (h1 : Clause1) (h2 : Clause2) (h3 : Clause3) (h4 : GlobalTheory.Published.KFiniteAnalyticUJ) :
    GlobalTheory.Published.HarishChandraModules :=
  ⟨fun p q h T => ⟨h1 p q h T, h2 p q h T, h3 p q h T⟩, h4⟩
end CompanionTheory.D.gk.HC
