-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.sTopRows_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:28:18.176157+00:00
-- url     : https://prove2.me/submissions/882cab0a-3bb3-4b7b-a77e-7d64e5d5fd9b

import Definitions.hex_8c.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RestCountUpOfSTop
import Definitions.hex_fe.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_UpperCountOfTopRows
import Theorems.hex_78.hex_01.Thm_Formalism_MainNotions_ColumnSystems_Pf_row_odd
import Theorems.hex_c3.hex_0b.Thm_Formalism_MainNotions_ColumnSystems_Pf_jE_S
import Theorems.hex_ed.hex_c2.Thm_Formalism_MainNotions_ColumnSystems_Pf_levW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
variable {s r : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ} (hK : SecondKernelAtLevel C0 CYb Cde Ck CD Cb CE1 CE2 Cc) :
    STopRowsAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by
  intro X _ hD hH hc j m hm rz ry hd z hz i hi
  have h1 := row_odd (LLv := (BD C0 CE1 CE2 X j m z.1).lettersAt z.2.1.1 z.2.1.2) (fun a => rfl) hz.2.2.1 i
  have e : (∑ l : Fin (segS X.TT j), if l.val < i.val + 1 then
        (((BD C0 CE1 CE2 X j m z.1).lettersAt z.2.1.1 z.2.1.2).deg ⟨2 * l.val, by omega⟩ : ℤ) else 0) =
      ∑ l : Fin (segS X.TT j), if l.val < i.val + 1 then (z.1.w l : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l.val < i.val + 1
    · rw [if_pos hl, if_pos hl, levW, if_pos (by omega), jE_S _ _ (by omega), Nat.sub_zero]
    · rw [if_neg hl, if_neg hl]
  rw [e] at h1
  have h2 := hK X hD hH hc j z.1 hz.1.1 i hi
  exact ⟨le_trans h1 h2.1, le_trans h1 h2.2⟩
end Formalism.MainNotions.ColumnSystems.Pf
