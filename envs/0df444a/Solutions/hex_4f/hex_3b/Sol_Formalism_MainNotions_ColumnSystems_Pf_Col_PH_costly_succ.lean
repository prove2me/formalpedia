-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Col.PH.costly_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:48:23.372178+00:00
-- url     : https://prove2.me/submissions/67bdea21-3cfa-452b-97d8-c9c8d83116ee

import Definitions.hex_22.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_b9.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NotCostlyZero
import Theorems.hex_5a.hex_3e.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_pos_le
import Theorems.hex_58.hex_f4.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_stepV
import Theorems.hex_a0.hex_0c.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_stepC
import Theorems.hex_f3.hex_7d.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_heights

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
theorem _root_.solution (h : PH vecc B ka nu) (i : Fin N) (c : ℤ) :
    IsCostly (muP nu ka) c i.succ ↔ colH (ka i.castSucc) c < colH (ka i.succ) c := by
  obtain ⟨e1, e2⟩ := h.heights i c
  have hm : nu (i.val + 1) ≤ nu (i.val + 2) := h.numono _
  have p1 : 1 ≤ colH (ka i.castSucc) c → c ≤ nu (i.val + 1) := fun hc => h.pos_le i.castSucc hc
  unfold IsCostly
  rw [e1, e2]
  cases hv : vecc i
  · have hc := h.nucov i hv
    have := h.stepC i hv c
    rw [hc]
    by_cases hx : 1 ≤ colH (ka i.castSucc) c
    · have := p1 hx
      split_ifs <;> omega
    · split_ifs <;> omega
  · obtain ⟨s1, s2, s3⟩ := h.stepV i hv c
    by_cases hlt : colH (ka i.castSucc) c < colH (ka i.succ) c
    · have := s3 hlt
      split_ifs <;> omega
    · by_cases hx : 1 ≤ colH (ka i.castSucc) c
      · have := p1 hx
        split_ifs <;> omega
      · split_ifs <;> omega
end PH
end Formalism.MainNotions.ColumnSystems.Pf.Col
