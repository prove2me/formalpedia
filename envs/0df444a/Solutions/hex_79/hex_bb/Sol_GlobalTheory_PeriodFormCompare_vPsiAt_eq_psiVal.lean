-- Prove2me | solution 1 for GlobalTheory.PeriodFormCompare.vPsiAt_eq_psiVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:28:28.340221+00:00
-- url     : https://prove2.me/submissions/ae3f9260-b755-46ee-8adc-fb213c1fc979

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Theorems.hex_90.hex_c5.Thm_GlobalTheory_PeriodFormCompare_isPsiCoord_toUnitK
import Theorems.hex_45.hex_24.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GeneratorValues_psiVal_eq
import Theorems.hex_9d.hex_13.Thm_GlobalTheory_PsiCoordLocal_exists_unit_of_coord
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
variable [IsLocalRing R] {C : Type} [NormedField C]
namespace GlobalTheory.PeriodFormCompare
theorem _root_.solution {v : LatticeVal R ℝ} {f : R →+* C} {p : ℕ} (hv : ReadsAt v f p) {D : DegPre R} {χ : D.X}
    (h : ∃ r, PsiCoord D χ r ∧ f r ≠ 0) : vPsiAt D f p χ = psiVal v D χ := by
  obtain ⟨r, hr, hf⟩ := h
  have h : ∃ r, PsiCoord D χ r := ⟨r, hr⟩
  have h0 := PsiCoordLocal.ne_zero_of_coord h.choose_spec
  obtain ⟨u, hu⟩ := PsiCoordLocal.exists_unit_of_coord h.choose_spec hr
  have hf' : f h.choose ≠ 0 := fun e => hf (by rw [hu, map_mul, e, mul_zero])
  rw [vPsiAt, dif_pos h, psiVal_eq v (isPsiCoord_toUnitK h.choose_spec h0), hv _ h0 hf']
end GlobalTheory.PeriodFormCompare
