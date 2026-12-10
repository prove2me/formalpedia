-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.nuS_cov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:07:53.117006+00:00
-- url     : https://prove2.me/submissions/2c1d2cac-a773-4319-a592-8c1808afc2c3

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_3d.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXCnt
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_91.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSum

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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.ColumnSystems.Pf.Col
variable (C0 CE1 CE2 mu : ℝ) (X : Loc) (β : GlobalTheory X) (j : Fin (numSeg X.TT))
namespace Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
theorem _root_.solution (l : ℕ) :
    nuS C0 CE1 CE2 mu X β j (2 * l + 1 + 1 + 1) = nuS C0 CE1 CE2 mu X β j (2 * l + 1 + 1) := by
  unfold nuS
  rw [if_neg (by omega), if_neg (by omega)]
  congr 1
  exact Finset.sum_congr rfl fun l' _ => if_congr (by omega) rfl rfl
end Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
