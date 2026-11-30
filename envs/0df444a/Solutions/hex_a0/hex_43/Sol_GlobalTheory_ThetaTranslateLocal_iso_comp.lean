-- Prove2me | solution 1 for GlobalTheory.ThetaTranslateLocal.iso_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:41:38.264299+00:00
-- url     : https://prove2.me/submissions/c7f0c57f-c940-42d8-857d-6c606d4ea20e

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithmStatement
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalFormStatement
import Definitions.hex_54.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditivePeriodExponentLinearStatement
import Definitions.hex_8c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorTrivializationExists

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
open GlobalTheory GlobalTheory.ThetaTranslateLocal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.ThetaTranslateLocal
theorem _root_.solution {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)}
    {j j' j'' : Fl g → Pt E g → ℂ} {φ φ' : Pt E g → ℂ}
    (h : IsBundleIso U τ M j j' φ) (h' : IsBundleIso U τ M j' j'' φ') :
    IsBundleIso U τ M j j'' (fun P => φ P * φ' P) := by
  refine ⟨h.1.mul h'.1, fun P hP => mul_ne_zero (h.2.1 P hP) (h'.2.1 P hP), fun l hl P hP => ?_⟩
  have e1 := h.2.2 l hl P hP
  have e2 := h'.2.2 l hl P hP
  calc φ (transl τ l P) * φ' (transl τ l P) * j l P
      = φ' (transl τ l P) * (φ (transl τ l P) * j l P) := by ring
    _ = φ' (transl τ l P) * j' l P * φ P := by rw [e1]; ring
    _ = j'' l P * (φ P * φ' P) := by rw [e2]; ring
end GlobalTheory.ThetaTranslateLocal
