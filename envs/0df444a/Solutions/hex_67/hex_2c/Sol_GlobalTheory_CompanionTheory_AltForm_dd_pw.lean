-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.dd_pw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:37:34.239091+00:00
-- url     : https://prove2.me/submissions/7ab0c889-7f6b-474f-b4f4-384b56cea4b7

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_5b.hex_33.Thm_GlobalTheory_CompanionTheory_AltForm_dd_one_apply
import Theorems.hex_0c.hex_2f.Thm_GlobalTheory_CompanionTheory_AltForm_cp_one_one_apply
import Theorems.hex_3a.hex_72.Thm_GlobalTheory_CompanionTheory_AltForm_tm_pw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AltForm
noncomputable section
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
variable {A : C ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.AltForm
theorem _root_.solution {a b : Co A 1} (ha : dd 1 a = 0) (hb : dd 1 b = 0) (h : 1 + 1 = 2) :
    dd 1 (pw a b) = -(cp h a b + cp h b a) := by
  funext s
  have ea := congrFun ha s
  have eb := congrFun hb s
  rw [dd_one_apply, Pi.zero_apply] at ea eb
  rw [dd_one_apply, tm_pw, tm_pw, tm_pw, Pi.neg_apply, Pi.add_apply, cp_one_one_apply, cp_one_one_apply]
  generalize tm s a (Fin.succAbove 0) _ = a0 at *
  generalize tm s a (Fin.succAbove 1) _ = a1 at *
  generalize tm s a (Fin.succAbove 2) _ = a2 at *
  generalize tm s b (Fin.succAbove 0) _ = b0 at *
  generalize tm s b (Fin.succAbove 1) _ = b1 at *
  generalize tm s b (Fin.succAbove 2) _ = b2 at *
  have e1 : a1 = a0 + a2 := by linear_combination -ea
  have e2 : b1 = b0 + b2 := by linear_combination -eb
  rw [e1, e2]; ring
end GlobalTheory.CompanionTheory.AltForm
