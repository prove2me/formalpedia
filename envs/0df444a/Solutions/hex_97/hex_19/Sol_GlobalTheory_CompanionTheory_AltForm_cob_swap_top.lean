-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.cob_swap_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:56:03.030152+00:00
-- url     : https://prove2.me/submissions/f949468b-375b-484a-ac42-7a46d73d6119

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_0f.hex_96.Thm_GlobalTheory_CompanionTheory_AltForm_cp_add_right
import Theorems.hex_e0.hex_13.Thm_GlobalTheory_CompanionTheory_AltForm_cp_assoc
import Theorems.hex_67.hex_2c.Thm_GlobalTheory_CompanionTheory_AltForm_dd_pw
import Theorems.hex_3b.hex_5e.Thm_GlobalTheory_CompanionTheory_AltForm_In_pw
import Theorems.hex_34.hex_56.Thm_GlobalTheory_CompanionTheory_AltForm_cob_top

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
theorem _root_.solution (hF : IsFil Φ Fil) {j : ℕ} {u : Co Φ.A j} (hu : In (Fil (j : ℤ)) u) (hdu : dd j u = 0)
    {a b : Co Φ.A 1} (ha : Coc Fil a) (hb : Coc Fil b) :
    Cob Fil (j + 2) (j + 1 + 1) (cp rfl (cp rfl u a) b + cp rfl (cp rfl u b) a) := by
  have h2 : j + 2 = j + 1 + 1 := rfl
  have e : cp rfl (cp rfl u a) b + cp rfl (cp rfl u b) a = cp h2 u (cp rfl a b + cp rfl b a) := by
    rw [cp_add_right, cp_assoc rfl rfl rfl h2, cp_assoc rfl rfl rfl h2]
  rw [e]
  exact cob_top hF hu hdu (In.pw hF ha.1 hb.1) (dd_pw ha.2 hb.2 rfl) h2
end GlobalTheory.CompanionTheory.AltForm
