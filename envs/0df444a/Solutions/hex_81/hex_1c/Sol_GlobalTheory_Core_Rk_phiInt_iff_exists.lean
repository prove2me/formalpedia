-- Prove2me | solution 1 for GlobalTheory.Core.Rk.phiInt_iff_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:48:04.429135+00:00
-- url     : https://prove2.me/submissions/65197773-7d53-4e54-9e8c-e9968dc4dbf8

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
theorem _root_.solution (N : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) :
    PhiInt D Am u N ↔ ∃ Φ, IsPhi D Am u Φ ∧ ∀ x ∈ N, Φ x ∈ (MtDual D Am).L := by
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨_, isPhi_Phi D Am u h, h'⟩
  · rintro ⟨Φ, h, h'⟩
    refine ⟨⟨Φ, h⟩, ?_⟩
    rw [← IsPhi.eq_Phi D Am u h]
    exact h'
end GlobalTheory.Core.Rk
