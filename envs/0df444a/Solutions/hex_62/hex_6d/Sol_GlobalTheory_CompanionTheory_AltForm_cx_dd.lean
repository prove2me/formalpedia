-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.cx_dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:39:58.19301+00:00
-- url     : https://prove2.me/submissions/115703c4-c3fe-4728-b50b-79d05ef1a35a

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_82.hex_04.Thm_GlobalTheory_CompanionTheory_AltForm_dd_zero_apply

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
theorem _root_.solution (hc : E.GrConst Fil) (σ : ∀ T : C, E.D ⟶ T) {q : ℕ} {x : Φ.A.obj E.D} (hx : x ∈ (Fil q).S E.D) :
    In (Fil ((q + 1 : ℕ) : ℤ)) (dd 0 (cx E σ x)) := fun s => by
  have hcast : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by push_cast; rfl
  rw [hcast, dd_zero_apply]
  have id1 : s.map (homOfLE (Fin.le_last (Fin.last 1))) = 𝟙 _ := by
    rw [← s.map_id]; rfl
  have e0 : tm s (cx E σ x) (Fin.succAbove 0) (Fin.strictMono_succAbove 0).monotone =
      (Φ.A.map (σ (s.obj (Fin.last 1)))).hom x := by
    change (Φ.A.map (s.map (homOfLE (Fin.le_last (Fin.last 1))))).hom _ = _
    rw [id1, Φ.A.map_id]; rfl
  have e1 : tm s (cx E σ x) (Fin.succAbove 1) (Fin.strictMono_succAbove 1).monotone =
      (Φ.A.map (σ (s.obj 0) ≫ s.map (homOfLE (Fin.le_last 0)))).hom x := by
    rw [Φ.A.map_comp]; rfl
  rw [e0, e1]
  exact hc q _ _ hx
end GlobalTheory.CompanionTheory.AltForm
