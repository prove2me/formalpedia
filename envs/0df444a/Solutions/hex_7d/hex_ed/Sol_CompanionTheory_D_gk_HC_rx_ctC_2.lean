-- Prove2me | solution 2 for CompanionTheory.D.gk.HC.rx_ctC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:46:39.380097+00:00
-- url     : https://prove2.me/submissions/f4a76be3-77ef-4378-8b08-722fcebf4a35

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_8c.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_DjCurveA
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_1e.hex_7a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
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
theorem solution (A : Formalism.BasicNotions.TH.Mat p q) : rx Aᴴ = (rx A)ᴴ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
