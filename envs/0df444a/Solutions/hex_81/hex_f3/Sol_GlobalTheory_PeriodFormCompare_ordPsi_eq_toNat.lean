-- Prove2me | solution 1 for GlobalTheory.PeriodFormCompare.ordPsi_eq_toNat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:29:25.111999+00:00
-- url     : https://prove2.me/submissions/67866d63-ce05-4635-86ae-4136207395c8

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Theorems.hex_94.hex_04.Thm_GlobalTheory_PeriodFormCompare_exists_ordPsi
import Theorems.hex_e0.hex_d6.Thm_GlobalTheory_PeriodFormCompare_psiOrd_vw_neg
import Theorems.hex_e6.hex_c4.Thm_GlobalTheory_PeriodFormEdge_ordPsi_of_pole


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
variable [IsDiscreteValuationRing R]
namespace GlobalTheory.PeriodFormCompare
theorem _root_.solution (D : DegPre R) (χ : D.X) : ordPsi D χ = ((psiOrd_vw D χ).toNat : ℕ∞) := by
  by_cases hI : D.PsiIn χ ⊤
  · obtain ⟨n, h1, h2⟩ := exists_ordPsi hI
    rw [h1, h2, Int.toNat_natCast]
  · rw [PeriodFormEdge.ordPsi_of_pole D χ hI, Int.toNat_eq_zero.2 (psiOrd_vw_neg hI).le]; rfl
end GlobalTheory.PeriodFormCompare
