-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tg_odd_ne_end
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:13:23.247575+00:00
-- url     : https://prove2.me/submissions/626ce63d-f310-4335-b9a2-c45534f819b8

import Definitions.hex_9d.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopWeightFalseZeroEqOne
import Definitions.hex_69.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCGlue
import Theorems.hex_18.hex_8d.Thm_Formalism_MainNotions_ColumnSystems_Pf_next_mem
import Theorems.hex_3c.hex_a6.Thm_Formalism_MainNotions_ColumnSystems_Pf_pos_mem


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
open Formalism.MainNotions.G MvPolynomial
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (X : Loc) (j j' : Fin (numSeg X.TT)) (i : Fin (segS X.TT j)) : topOdd X j i ≠ topEnd X j' := by
  intro h
  have e : segPos X.TT j i = segNext X.TT j' := congrArg Subtype.val h
  exact (pos_mem X.TT j i).2 (e ▸ (next_mem X.TT j').2)
end Formalism.MainNotions.ColumnSystems.Pf
