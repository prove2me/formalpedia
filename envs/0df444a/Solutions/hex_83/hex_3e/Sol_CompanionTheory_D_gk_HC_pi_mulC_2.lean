-- Prove2me | solution 2 for CompanionTheory.D.gk.HC.pi_mulC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:54:43.167036+00:00
-- url     : https://prove2.me/submissions/0757813c-a62a-45a9-a4ec-7bda18cb9d03

import Definitions.hex_d0.hex_c5.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_AdmissibleVectors
import Definitions.hex_24.hex_49.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_BoundedOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH (GrpData URep GKMod Mat upq KFin)
variable {p q : ℕ} {T : GrpData p q}
theorem solution (πU : URep T) (g h : T.G) (v : πU.H) : πU.π (g * h) v = πU.π g (πU.π h v) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
