-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.ca_coc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:55:54.993605+00:00
-- url     : https://prove2.me/submissions/b8cd3019-80c6-4741-8c48-326a258323a8

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_5b.hex_33.Thm_GlobalTheory_CompanionTheory_AltForm_dd_one_apply
import Theorems.hex_b8.hex_a4.Thm_GlobalTheory_CompanionTheory_AltForm_In_ofJ
import Theorems.hex_c4.hex_1a.Thm_GlobalTheory_CompanionTheory_AltForm_a_comp
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem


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
theorem _root_.solution (hF : IsFil Φ Fil) (σ : ∀ T : C, E.D ⟶ T) (i : Fin d) : Coc Fil (ca E σ i) := by
  refine ⟨In.ofJ hF fun s => E.mem i _ _, ?_⟩
  funext s
  rw [dd_one_apply]
  have id2 : s.map (homOfLE (Fin.le_last (Fin.last 2))) = 𝟙 _ := by
    rw [← s.map_id]; rfl
  have e : s.map (homOfLE (show (0 : Fin 3) ≤ Fin.last 2 by decide)) =
      s.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ≫ s.map (homOfLE (show (1 : Fin 3) ≤ Fin.last 2 by decide)) := by
    rw [← s.map_comp]; rfl
  have e0 : tm s (ca E σ i) (Fin.succAbove 0) (Fin.strictMono_succAbove 0).monotone =
      E.a σ i (s.map (homOfLE (show (1 : Fin 3) ≤ Fin.last 2 by decide))) := by
    change (Φ.A.map (s.map (homOfLE (Fin.le_last (Fin.last 2))))).hom _ = _
    rw [id2, Φ.A.map_id]; rfl
  have e1 : tm s (ca E σ i) (Fin.succAbove 1) (Fin.strictMono_succAbove 1).monotone =
      E.a σ i (s.map (homOfLE (show (0 : Fin 3) ≤ Fin.last 2 by decide))) := by
    change (Φ.A.map (s.map (homOfLE (Fin.le_last (Fin.last 2))))).hom _ = _
    rw [id2, Φ.A.map_id]; rfl
  have e2 : tm s (ca E σ i) (Fin.succAbove 2) (Fin.strictMono_succAbove 2).monotone =
      (Φ.A.map (s.map (homOfLE (show (1 : Fin 3) ≤ Fin.last 2 by decide)))).hom
        (E.a σ i (s.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)))) := rfl
  rw [e0, e1, e2, e, a_comp]
  change _ = (0 : Φ.A.obj _)
  ring
end GlobalTheory.CompanionTheory.AltForm
