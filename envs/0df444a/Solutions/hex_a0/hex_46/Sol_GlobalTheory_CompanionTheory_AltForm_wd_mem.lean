-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.wd_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:43:31.175149+00:00
-- url     : https://prove2.me/submissions/bf693e00-26ee-4ab5-858e-2c3575c35d58

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_c4.hex_c8.Thm_GlobalTheory_CompanionTheory_AltForm_cp_zero_right
import Theorems.hex_6b.hex_5e.Thm_GlobalTheory_CompanionTheory_AltForm_cp_zero_left
import Theorems.hex_76.hex_6c.Thm_GlobalTheory_CompanionTheory_AltForm_dd_cp
import Theorems.hex_0c.hex_09.Thm_GlobalTheory_CompanionTheory_AltForm_dd_one
import Theorems.hex_08.hex_aa.Thm_P2M_GlobalTheory_CompanionTheory_AltForm_In_mulc__ae8fb6f8f2a0
import Theorems.hex_12.hex_c0.Thm_GlobalTheory_CompanionTheory_AltForm_In_unit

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
theorem _root_.solution (hF : IsFil Φ Fil) : ∀ (j : ℕ) (c : Fin j → Co Φ.A 1), (∀ k, Coc Fil (c k)) →
    In (Fil (j : ℤ)) (wd j c) ∧ dd j (wd j c) = 0
  | 0, c, _ => ⟨In.unit hF, dd_one⟩
  | j + 1, c, hc => by
    obtain ⟨h1, h2⟩ := solution hF j (c ∘ Fin.castSucc) (fun k => hc _)
    refine ⟨In.mulc' hF rfl h1 (hc _).1 rfl, ?_⟩
    change dd (j + 1) (cp rfl _ _) = 0
    rw [dd_cp, h2, (hc _).2, cp_zero_left, cp_zero_right, smul_zero, add_zero]
end GlobalTheory.CompanionTheory.AltForm
