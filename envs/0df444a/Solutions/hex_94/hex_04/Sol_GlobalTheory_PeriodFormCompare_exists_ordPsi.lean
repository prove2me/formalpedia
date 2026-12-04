-- Prove2me | solution 1 for GlobalTheory.PeriodFormCompare.exists_ordPsi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:28:28.376318+00:00
-- url     : https://prove2.me/submissions/2448bb57-a0ad-4e24-8174-34a6c21ea60d

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Theorems.hex_90.hex_c5.Thm_GlobalTheory_PeriodFormCompare_isPsiCoord_toUnitK
import Theorems.hex_73.hex_fc.Thm_GlobalTheory_PeriodFormCompare_exists_psiCoord_iff
import Theorems.hex_09.hex_f1.Thm_GlobalTheory_PeriodFormCompare_exists_ord
import Theorems.hex_45.hex_24.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GeneratorValues_psiVal_eq
import Theorems.hex_4a.hex_cf.Thm_GlobalTheory_PeriodFormEdge_psiIn_iff
import Theorems.hex_5f.hex_b4.Thm_GlobalTheory_PsiCoordLocal_ne_zero_of_coord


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
theorem _root_.solution {D : DegPre R} {χ : D.X} (hI : D.PsiIn χ ⊤) :
    ∃ n : ℕ, ordPsi D χ = n ∧ psiOrd_vw D χ = n := by
  obtain ⟨r, hr⟩ := (exists_psiCoord_iff D χ).2 hI
  have h0 := PsiCoordLocal.ne_zero_of_coord hr
  obtain ⟨n, h1, h2⟩ := exists_ord r h0
  refine ⟨n, ?_, (psiVal_eq _ (isPsiCoord_toUnitK hr h0)).trans h2⟩
  unfold ordPsi
  simp only [PeriodFormEdge.psiIn_iff hr]
  exact h1
end GlobalTheory.PeriodFormCompare
