-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Col.PH.not_costly_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:36:19.509711+00:00
-- url     : https://prove2.me/submissions/8a2627cc-139c-40cc-82a0-11d22662f46b

import Definitions.hex_22.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_b9.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NotCostlyZero
import Theorems.hex_aa.hex_77.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_nonneg
import Theorems.hex_b6.hex_8a.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_heights0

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
namespace PH
theorem _root_.solution (h : PH vecc B ka nu) (c : ℤ) : ¬ IsCostly (muP nu ka) c 0 := by
  unfold IsCostly
  obtain ⟨h1, h2⟩ := h.heights0 c
  rw [h1, h2]
  have := h.nonneg 1
  have := h.hK
  split_ifs <;> omega
end PH
end Formalism.MainNotions.ColumnSystems.Pf.Col
