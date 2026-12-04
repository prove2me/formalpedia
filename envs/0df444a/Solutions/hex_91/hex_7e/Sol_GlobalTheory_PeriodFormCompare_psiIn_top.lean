-- Prove2me | solution 1 for GlobalTheory.PeriodFormCompare.psiIn_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:51:05.169127+00:00
-- url     : https://prove2.me/submissions/c7f28f15-a1e0-4f7c-8b1f-560c87a6dcd1

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Theorems.hex_d0.hex_03.Thm_GlobalTheory_PsiCoordLocal_main
import Theorems.hex_f7.hex_2e.Thm_GlobalTheory_PsiZero_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneratorValues
open GlobalTheory GlobalTheory.PeriodFormCompare
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.PeriodFormCompare
theorem _root_.solution {I : Ideal R} (D : DegData R I) (χ : D.toPre.X) : D.toPre.PsiIn χ ⊤ := by
  by_cases h : χ = 0
  · subst h; exact (PsiZero.main R D.toPre).1 D.tau_bimult
  · exact (PsiZero.main R D.toPre).2 χ I ⊤ le_top (D.psi_pos χ h)
end GlobalTheory.PeriodFormCompare
