-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.form_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:43:35.379999+00:00
-- url     : https://prove2.me/submissions/cd0f775c-4ec9-4b6c-8a6a-5944b9ad2957

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_af.hex_d3.Thm_GlobalTheory_CompanionTheory_AltForm_cp_apply
import Theorems.hex_1a.hex_fc.Thm_GlobalTheory_CompanionTheory_AltForm_tm_congr
import Theorems.hex_7f.hex_24.Thm_GlobalTheory_CompanionTheory_AltForm_tm_id
import Theorems.hex_48.hex_48.Thm_GlobalTheory_CompanionTheory_AltForm_wd_apply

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
variable {d : ℕ} (E : Frame Φ d)
namespace GlobalTheory.CompanionTheory.AltForm
theorem _root_.solution (σ : ∀ T : C, E.D ⟶ T) {j : ℕ} (I : Fin j → Fin d) (x : Φ.A.obj E.D) :
    E.form σ I x = cp (Nat.add_zero j) (wd j fun k => ca E σ (I k)) (cx E σ x) := by
  funext s
  rw [cp_apply, tm_congr s _ (CH.front_mono _) monotone_id (funext fun i => Fin.ext (by simp [CH.front])), tm_id, wd_apply]
  have id1 : s.map (homOfLE (Fin.le_last (CH.back (Nat.add_zero j) (Fin.last 0)))) = 𝟙 _ := by
    rw [← s.map_id]; rfl
  refine congrArg₂ (· * ·) rfl ?_
  change _ = (Φ.A.map (s.map (homOfLE (Fin.le_last (CH.back (Nat.add_zero j) (Fin.last 0)))))).hom _
  rw [id1, Φ.A.map_id]
  rfl
end GlobalTheory.CompanionTheory.AltForm
