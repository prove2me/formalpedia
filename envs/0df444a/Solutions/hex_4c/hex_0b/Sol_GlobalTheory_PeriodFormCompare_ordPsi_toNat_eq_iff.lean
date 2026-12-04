-- Prove2me | solution 1 for GlobalTheory.PeriodFormCompare.ordPsi_toNat_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:35:50.939512+00:00
-- url     : https://prove2.me/submissions/104dbdb2-0e4a-40e9-a918-24550a4da9d6

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Theorems.hex_94.hex_04.Thm_GlobalTheory_PeriodFormCompare_exists_ordPsi
import Theorems.hex_e0.hex_d6.Thm_GlobalTheory_PeriodFormCompare_psiOrd_vw_neg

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
theorem _root_.solution (D : DegPre R) (χ : D.X) :
    ((ordPsi D χ).toNat : ℤ) = psiOrd_vw D χ ↔ D.PsiIn χ ⊤ := by
  constructor
  · intro h
    by_contra hI
    have := psiOrd_vw_neg hI
    omega
  · intro hI
    obtain ⟨n, h1, h2⟩ := exists_ordPsi hI
    rw [h1, h2, ENat.toNat_coe]
end GlobalTheory.PeriodFormCompare
