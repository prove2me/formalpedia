-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.dd_one_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:08:55.022045+00:00
-- url     : https://prove2.me/submissions/3a712ef2-6aa2-49ea-851b-1a8784fd066e

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_a8.hex_cc.Thm_GlobalTheory_CompanionTheory_AltForm_dd_apply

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
theorem _root_.solution (f : Co A 1) (s : ComposableArrows C 2) :
    dd 1 f s = tm s f (Fin.succAbove 0) (Fin.strictMono_succAbove 0).monotone
      - tm s f (Fin.succAbove 1) (Fin.strictMono_succAbove 1).monotone
      + tm s f (Fin.succAbove 2) (Fin.strictMono_succAbove 2).monotone := by
  rw [dd_apply, Fin.sum_univ_three]
  simp [sub_eq_add_neg]
end GlobalTheory.CompanionTheory.AltForm
