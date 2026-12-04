-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.rx_injC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:59:35.605802+00:00
-- url     : https://prove2.me/submissions/03e443cc-fefe-45d3-8303-85b290ff70c8

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_8c.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_DjCurveA
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_1e.hex_7a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
import Theorems.hex_3d.hex_4e.Thm_CompanionTheory_D_gk_HC_ixC_rx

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
open Formalism.BasicNotions.TH (GrpData URep GKMod)
variable {p q : ℕ}
namespace CompanionTheory.D.gk.HC
theorem _root_.solution {A B : Formalism.BasicNotions.TH.Mat p q} (h : rx A = rx B) : A = B := by
  rw [← ixC_rx A, h, ixC_rx]
end CompanionTheory.D.gk.HC
