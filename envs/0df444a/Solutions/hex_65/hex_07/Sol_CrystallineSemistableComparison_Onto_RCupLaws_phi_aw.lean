-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.RCupLaws.phi_aw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:30:06.879287+00:00
-- url     : https://prove2.me/submissions/edbe9c49-2ddf-4093-81f2-c1dfdeb37fd1

import Mathlib
import Definitions.hex_84.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeKill
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Definitions.hex_85.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_CupLaws
import Theorems.hex_6d.hex_b6.Thm_CrystallineSemistableComparison_Onto_RCupLaws_phi_single
import Theorems.hex_9b.hex_7c.Thm_CrystallineSemistableComparison_Onto_RCupLaws_val_pos
import Theorems.hex_95.hex_30.Thm_CrystallineSemistableComparison_Onto_RCupLaws_val_neg
import Theorems.hex_8b.hex_8a.Thm_GlobalTheory_CatH_DSq_term_congr
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_ext
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_2c.hex_89.Thm_P2M_UpperTheory_Reformulated_B_AlternatingSumZero_alt_sum_zero__63f680df5f4c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg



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
theorem _root_.solution {n : ℕ} (h : p + q = n) (s : ComposableArrows C n) : phi P f g s (Pr.aw n) = P.cupC h f g s := by
  rw [Pr.aw, map_sum, Finset.sum_eq_single (⟨p, by omega⟩ : Fin (n + 1))]
  · rw [phi_single, one_smul, val_pos P f g s _ ⟨rfl, show n - p = q by omega⟩, CrystallineSemistableComparison.Auxff.cupC_apply]
    exact congrArg₂ (fun x y => P.μ _ x y)
      (CH.term_congr F₁ s f _ _ (funext fun i => Fin.ext rfl))
      (CH.term_congr F₂ s g _ _ (funext fun i => Fin.ext (show (i : ℕ) + p = p + i from Nat.add_comm _ _)))
  · intro b _ hb
    rw [phi_single, val_neg, smul_zero]
    rintro ⟨h1, -⟩
    exact hb (Fin.ext h1)
  · intro hb
    exact absurd (Finset.mem_univ _) hb
end CrystallineSemistableComparison.Onto.RCupLaws
