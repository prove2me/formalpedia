-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.position_le_segment_end
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:46:32.289411+00:00
-- url     : https://prove2.me/submissions/45406ae1-91ff-4678-9f85-d810db23cc47

import Definitions.hex_8a.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColDef
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Theorems.hex_fd.hex_53.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_posS_zero
import Theorems.hex_2a.hex_42.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_posS_succ_lt
import Theorems.hex_d9.hex_78.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_posS_succ_ge
import Theorems.hex_c3.hex_5e.Thm_Formalism_MainNotions_ColumnSystems_Pf_dist_pos_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial
variable (X : Loc) (j : Fin (numSeg X.TT))
namespace Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
theorem _root_.solution (i : Fin (2 * segS X.TT j + 1 + 1)) : posS X j i ≤ zS X j := by
  refine Fin.cases ?_ (fun a => ?_) i
  · rw [posS_zero]; unfold zS; omega
  · by_cases h : (a : ℕ) < 2 * segS X.TT j
    · rw [posS_succ_lt X j a h]; unfold zS
      have := (dist_pos_lt X.TT j ⟨(a : ℕ) / 2, by omega⟩).2
      omega
    · rw [posS_succ_ge X j a h]; unfold zS; exact le_rfl
end Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
