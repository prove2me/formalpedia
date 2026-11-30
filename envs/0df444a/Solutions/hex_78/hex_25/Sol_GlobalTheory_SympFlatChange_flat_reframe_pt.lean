-- Prove2me | solution 1 for GlobalTheory.SympFlatChange.flat_reframe_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:57:20.789137+00:00
-- url     : https://prove2.me/submissions/21b8e927-5e65-4bf6-8934-9b099f95bcc2

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm
import Theorems.hex_3a.hex_b3.Thm_GlobalTheory_SympFlatChange_flatOf_per
import Theorems.hex_e1.hex_ab.Thm_GlobalTheory_SympFlatChange_per_flatOf
import Theorems.hex_8a.hex_88.Thm_GlobalTheory_SympFlatChange_per_moeb
import Theorems.hex_55.hex_db.Thm_GlobalTheory_SympFlatChange_isUnit_im_det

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
theorem _root_.solution {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {τ : E → Matrix (Fin g) (Fin g) ℂ} (γ : Sp g) (P : Pt E g) (hS : IsSiegel (τ P.1))
    (hS' : IsSiegel (moeb γ (τ P.1))) (hY : IsUnit (den γ (τ P.1))) :
    flat (fun b => moeb γ (τ b)) (reframe τ γ P) = flat τ P ᵥ* (γ⁻¹).mat := by
  have h := per_moeb γ hY (flatOf (τ P.1) P.2)
  rw [per_flatOf (isUnit_im_det hS)] at h
  show flatOf (moeb γ (τ P.1)) (P.2 ᵥ* (den γ (τ P.1))⁻¹) = flatOf (τ P.1) P.2 ᵥ* _
  rw [← h, flatOf_per (isUnit_im_det hS')]
end GlobalTheory.SympFlatChange
