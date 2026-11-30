-- Prove2me | solution 1 for GlobalTheory.Core.Rk.htPhiLe_iff_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:16:52.2393+00:00
-- url     : https://prove2.me/submissions/89b22f07-3670-4fc4-b4bc-e3b3373d876c

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Theorems.hex_48.hex_1b.Thm_GlobalTheory_Core_Rk_isPhi_Phi
import Theorems.hex_2a.hex_72.Thm_GlobalTheory_Core_Rk_IsPhi_eq_Phi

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
open NumberField Formalism.BasicNotions Module
variable (D : D7) (Am : AmbForm D (RowSide.sharp D)) (u : D.what₂.Word)
namespace GlobalTheory.Core.Rk
theorem _root_.solution (h : ℝ) : HtPhiLe D Am u h ↔ ∃ Φ, IsPhi D Am u Φ ∧
    (Φ ≠ 0 → Formalism.HN.htMap (D.div.Nu u).b (D.div.Nu u).X (MtDual D Am).b (MtDual D Am).X Φ ≤ h) := by
  constructor
  · rintro ⟨hr, h'⟩
    exact ⟨_, isPhi_Phi D Am u hr, h'⟩
  · rintro ⟨Φ, hΦ, h'⟩
    refine ⟨⟨Φ, hΦ⟩, ?_⟩
    unfold htPhi
    rw [← IsPhi.eq_Phi D Am u hΦ]
    exact h'
end GlobalTheory.Core.Rk
