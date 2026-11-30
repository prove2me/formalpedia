-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Col.pos_of_colH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:06:06.515506+00:00
-- url     : https://prove2.me/submissions/5ceb0fca-bf44-4719-8da1-66183dffb355

import Definitions.hex_22.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_b9.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NotCostlyZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.Col
variable {N K : ℕ}
variable {vecc : Fin N → Bool} {B : Fin N → ℕ} {ka : Fin (N + 1) → Fin K → ℤ} {nu : ℕ → ℤ}
namespace Formalism.MainNotions.ColumnSystems.Pf.Col
theorem _root_.solution {n : ℕ} {mu : Fin n → ℤ} {c : ℤ} (h : 1 ≤ colH mu c) : ∃ b, c ≤ mu b := by
  unfold colH at h
  obtain ⟨b, hb⟩ := Finset.card_pos.1 h
  exact ⟨b, (Finset.mem_filter.1 hb).2⟩
end Formalism.MainNotions.ColumnSystems.Pf.Col
