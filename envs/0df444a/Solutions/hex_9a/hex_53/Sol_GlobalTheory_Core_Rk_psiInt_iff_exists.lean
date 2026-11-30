-- Prove2me | solution 1 for GlobalTheory.Core.Rk.psiInt_iff_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:59:25.029165+00:00
-- url     : https://prove2.me/submissions/54854928-1f01-4f16-a6da-f6e2b75fb747

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_a3.hex_66.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HtPsiLeIffExists
import Theorems.hex_1e.hex_eb.Thm_GlobalTheory_Core_Rk_IsPsi_eq_Psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions
variable (D : D7) (u : D.what₂.Word)
namespace GlobalTheory.Core.Rk
theorem _root_.solution (N : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) :
    PsiInt D u N ↔ ∃ Ψ, IsPsi D u Ψ ∧ ∀ x ∈ N, Ψ x ∈ (Pt D u).L := by
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨_, isPsi_Psi D u h, h'⟩
  · rintro ⟨Ψ, h, h'⟩
    refine ⟨⟨Ψ, h⟩, ?_⟩
    rw [← IsPsi.eq_Psi D u h]
    exact h'
end GlobalTheory.Core.Rk
