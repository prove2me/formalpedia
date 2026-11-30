-- Prove2me | solution 1 for GlobalTheory.SquareIso.iso_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:05:33.365983+00:00
-- url     : https://prove2.me/submissions/fe355c46-9858-4ca7-a8f8-49d84d1c90fc

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_08.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobalStatement
import Definitions.hex_d6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationLocalFactorSystemStatement
import Definitions.hex_33.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareIsomorphism
import Theorems.hex_97.hex_f3.Thm_GlobalTheory_SquareIso_transl_mem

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
open GlobalTheory GlobalTheory.SquareIso
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
variable {B U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)}
  {j₁ j₂ j₃ j₁' j₂' : Fl g → Pt E g → ℂ} {φ ψ : Pt E g → ℂ}
namespace GlobalTheory.SquareIso
theorem _root_.solution (h : IsBundleIso B τ M j₁ j₂ φ) :
    IsBundleIso B τ M j₂ j₁ (fun P => (φ P)⁻¹) := by
  refine ⟨h.1.inv h.2.1, fun P hP => inv_ne_zero (h.2.1 P hP), fun l hl P hP => ?_⟩
  have e := h.2.2 l hl P hP
  have a := h.2.1 _ (transl_mem τ l hP)
  have b := h.2.1 P hP
  field_simp
  linear_combination -e
end GlobalTheory.SquareIso
