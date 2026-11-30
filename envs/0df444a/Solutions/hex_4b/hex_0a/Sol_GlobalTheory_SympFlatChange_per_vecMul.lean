-- Prove2me | solution 1 for GlobalTheory.SympFlatChange.per_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:37:47.836577+00:00
-- url     : https://prove2.me/submissions/02579faf-6bb4-4b97-ba47-5b35418f0ab8

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm
import Theorems.hex_37.hex_db.Thm_GlobalTheory_SympFlatChange_pC_vecMul
import Theorems.hex_1f.hex_43.Thm_GlobalTheory_SympFlatChange_qC_vecMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SympFlatChange
namespace GlobalTheory.SympFlatChange
theorem _root_.solution {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (y : Fl g) (γ : Sp g) :
    per τ (y ᵥ* γ.mat) = pC y ᵥ* (γ.mat.toBlocks₁₁.map (fun t : ℝ => (t : ℂ)) * τ +
      γ.mat.toBlocks₁₂.map (fun t : ℝ => (t : ℂ))) + qC y ᵥ* den γ τ := by
  have h1 := pC_vecMul y γ
  have h2 := qC_vecMul y γ
  show pC (y ᵥ* γ.mat) ᵥ* τ + qC (y ᵥ* γ.mat) = _
  rw [h1, h2]
  simp only [den, add_vecMul, vecMul_add, vecMul_vecMul]
  abel
end GlobalTheory.SympFlatChange
