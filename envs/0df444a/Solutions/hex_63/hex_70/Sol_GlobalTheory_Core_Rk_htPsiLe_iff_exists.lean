-- Prove2me | solution 1 for GlobalTheory.Core.Rk.htPsiLe_iff_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:57:58.135277+00:00
-- url     : https://prove2.me/submissions/883248bc-dfe7-4bf2-a447-03f752f90288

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
theorem _root_.solution (h : ℝ) : HtPsiLe D u h ↔ ∃ Ψ, IsPsi D u Ψ ∧
    (Ψ ≠ 0 → Formalism.HN.htMap (D.div.Nu u).b (D.div.Nu u).X (Pt D u).b (Pt D u).X Ψ ≤ h) := by
  constructor
  · rintro ⟨hr, h'⟩
    exact ⟨_, isPsi_Psi D u hr, h'⟩
  · rintro ⟨Ψ, hΨ, h'⟩
    refine ⟨⟨Ψ, hΨ⟩, ?_⟩
    unfold htPsi
    rw [← IsPsi.eq_Psi D u hΨ]
    exact h'
end GlobalTheory.Core.Rk
