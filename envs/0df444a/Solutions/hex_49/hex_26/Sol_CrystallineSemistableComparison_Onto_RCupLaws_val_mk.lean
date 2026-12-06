-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.RCupLaws.val_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:29:51.043533+00:00
-- url     : https://prove2.me/submissions/ef7e0486-91f4-4e9f-8c5a-eb1691477f72

import Mathlib
import Definitions.hex_84.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeKill
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Definitions.hex_85.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_CupLaws
import Theorems.hex_9b.hex_7c.Thm_CrystallineSemistableComparison_Onto_RCupLaws_val_pos
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_2c.hex_89.Thm_P2M_UpperTheory_Reformulated_B_AlternatingSumZero_alt_sum_zero__63f680df5f4c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry
universe w v u
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.RCupLaws
open GlobalTheory.EtC
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ F₂ F₃ : C ⥤ ModuleCat.{w} R}
variable (P : CH.Pairing F₁ F₂ F₃) {p q : ℕ} (f : CH.Cn F₁ p) (g : CH.Cn F₂ q)
namespace CrystallineSemistableComparison.Onto.RCupLaws
theorem _root_.solution {N : ℕ} (s : ComposableArrows C N) (α : SimplexCategory.mk p ⟶ SimplexCategory.mk N)
    (β : SimplexCategory.mk q ⟶ SimplexCategory.mk N) :
    val P f g s ⟨p, q, α, β⟩ = P.μ _ (CH.term F₁ s f (fun i : Fin (p + 1) => α.toOrderHom i) α.toOrderHom.monotone)
      (CH.term F₂ s g (fun i : Fin (q + 1) => β.toOrderHom i) β.toOrderHom.monotone) :=
  val_pos P f g s _ ⟨rfl, rfl⟩
end CrystallineSemistableComparison.Onto.RCupLaws
