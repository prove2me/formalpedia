-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.ca_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:45:44.446809+00:00
-- url     : https://prove2.me/submissions/0c0c6049-b6bb-44b1-88bd-721b5c739cde

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_82.hex_04.Thm_GlobalTheory_CompanionTheory_AltForm_dd_zero_apply
import Theorems.hex_02.hex_bb.Thm_GlobalTheory_CompanionTheory_AltForm_In_add
import Theorems.hex_6e.hex_f2.Thm_GlobalTheory_CompanionTheory_AltForm_Cob_add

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
theorem _root_.solution (σ σ' : ∀ T : C, E.D ⟶ T) (i : Fin d) : ca E σ' i - ca E σ i = dd 0 (cb E σ σ' i) := by
  funext s
  rw [dd_zero_apply]
  have id1 : s.map (homOfLE (Fin.le_last (Fin.last 1))) = 𝟙 _ := by
    rw [← s.map_id]; rfl
  have e0 : tm s (cb E σ σ' i) (Fin.succAbove 0) (Fin.strictMono_succAbove 0).monotone =
      E.τ i (σ (s.obj (Fin.last 1))) (σ' (s.obj (Fin.last 1))) := by
    change (Φ.A.map (s.map (homOfLE (Fin.le_last (Fin.last 1))))).hom _ = _
    rw [id1, Φ.A.map_id]; rfl
  have e1 : tm s (cb E σ σ' i) (Fin.succAbove 1) (Fin.strictMono_succAbove 1).monotone =
      E.τ i (σ (s.obj 0) ≫ s.map (homOfLE (Fin.le_last 0))) (σ' (s.obj 0) ≫ s.map (homOfLE (Fin.le_last 0))) :=
    (E.nat i _ _ _).symm
  rw [e0, e1]
  change E.τ i (σ' _ ≫ _) (σ' _) - E.τ i (σ _ ≫ _) (σ _) = _
  have h1 := E.add i (σ (s.obj 0) ≫ s.map (homOfLE (Fin.le_last 0))) (σ' (s.obj 0) ≫ s.map (homOfLE (Fin.le_last 0)))
    (σ' (s.obj (Fin.last 1)))
  have h2 := E.add i (σ (s.obj 0) ≫ s.map (homOfLE (Fin.le_last 0))) (σ (s.obj (Fin.last 1))) (σ' (s.obj (Fin.last 1)))
  linear_combination h2 - h1
end GlobalTheory.CompanionTheory.AltForm
