-- Prove2me | solution 1 for GlobalTheory.PeriodFormCompare.exists_psiCoord_of_isPsiCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:13.897041+00:00
-- url     : https://prove2.me/submissions/65bf5fae-e70e-4418-928b-b03466a7c2f9

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Theorems.hex_9b.hex_a5.Thm_GlobalTheory_PeriodFormCompare_psiCoord_iff
import Theorems.hex_73.hex_fc.Thm_GlobalTheory_PeriodFormCompare_exists_psiCoord_iff
import Theorems.hex_01.hex_c8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GeneratorValues_IsPsiCoord_unique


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
theorem _root_.solution [IsLocalRing R] {D : DegPre R} {χ : D.X} (hI : D.PsiIn χ ⊤)
    {x : (FractionRing R)ˣ} (hx : IsPsiCoord D χ x) :
    ∃ r, PsiCoord D χ r ∧ x.val = algebraMap R (FractionRing R) r := by
  obtain ⟨r, hr⟩ := (exists_psiCoord_iff D χ).2 hI
  obtain ⟨y, hy, e⟩ := (psiCoord_iff D χ r).1 hr
  obtain ⟨u, hu⟩ := hx.unique hy
  have : x.val = algebraMap R (FractionRing R) (u * r) := by
    rw [hu, map_mul, ← e]; rfl
  exact ⟨u * r, (psiCoord_iff D χ _).2 ⟨x, hx, this⟩, this⟩
end GlobalTheory.PeriodFormCompare
