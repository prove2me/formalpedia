-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.inner_piC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:50:09.528047+00:00
-- url     : https://prove2.me/submissions/6a7ea456-7dc5-4997-9358-fe1caa4b1e02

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
namespace CompanionTheory.D.gk.HC
theorem _root_.solution (πU : URep T) (g : T.G) (a b : πU.H) : ⟪πU.π g a, πU.π g b⟫_ℂ = ⟪a, b⟫_ℂ :=
  (LinearIsometry.mk (πU.π g : πU.H →ₗ[ℂ] πU.H) (πU.isom g)).inner_map_map a b
end CompanionTheory.D.gk.HC
