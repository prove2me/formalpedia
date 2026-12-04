-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.Cob.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:37:02.353623+00:00
-- url     : https://prove2.me/submissions/b1139446-a160-40d5-8464-c936111cb8f2

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_13.hex_41.Thm_GlobalTheory_CompanionTheory_AltForm_dd_add
import Theorems.hex_02.hex_bb.Thm_GlobalTheory_CompanionTheory_AltForm_In_add
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_CompanionTheory_AltForm_In_zero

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
variable {Φ : PDF R C} {Fil : ℤ → IdF Φ.A}
namespace GlobalTheory.CompanionTheory.AltForm
namespace Cob
theorem _root_.solution {m n : ℕ} {z z' : Co Φ.A n} (h : Cob Fil m n z) (h' : Cob Fil m n z') : Cob Fil m n (z + z') := by
  cases n with
  | zero => exact In.add h h'
  | succ n =>
    obtain ⟨b, hb, he⟩ := h
    obtain ⟨b', hb', he'⟩ := h'
    refine ⟨b + b', hb.add hb', ?_⟩
    have e : z + z' - dd n (b + b') = (z - dd n b) + (z' - dd n b') := by rw [dd_add]; abel
    rw [e]; exact he.add he'
end Cob
end GlobalTheory.CompanionTheory.AltForm
