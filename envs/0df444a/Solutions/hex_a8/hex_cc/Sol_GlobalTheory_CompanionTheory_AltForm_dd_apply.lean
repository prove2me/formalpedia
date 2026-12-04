-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.dd_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:05:57.651371+00:00
-- url     : https://prove2.me/submissions/e9d89e14-1855-46da-b1df-5220d27868a2

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating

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
theorem _root_.solution {n : ℕ} (f : Co A n) (s : ComposableArrows C (n + 1)) :
    dd n f s = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • tm s f i.succAbove (Fin.strictMono_succAbove i).monotone := rfl
end GlobalTheory.CompanionTheory.AltForm
