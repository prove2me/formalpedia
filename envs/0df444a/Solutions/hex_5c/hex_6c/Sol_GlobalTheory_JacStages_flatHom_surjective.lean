-- Prove2me | solution 1 for GlobalTheory.JacStages.flatHom_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T18:21:07.499468+00:00
-- url     : https://prove2.me/submissions/e4a1c53d-106e-4bf2-9ef1-74f82c17e153

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientOfEquiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory GlobalTheory.JacStages
variable {s : ℕ} {t : Fin s → ℕ}
namespace GlobalTheory.JacStages
theorem _root_.solution (Γ : ∀ a, Fin (t a) → Type) [∀ a b, Group (Γ a b)] :
    Function.Surjective (flatHom Γ) := by
  have h : ⇑(flatHom Γ) = (Equiv.piCongrLeft' (fun p : Σ a, Fin (t a) => Γ p.1 p.2) finSigmaFinEquiv) ∘
      (Equiv.piCurry fun a b => Γ a b).symm := rfl
  rw [h]
  exact (Equiv.surjective _).comp (Equiv.surjective _)
end GlobalTheory.JacStages
