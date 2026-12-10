-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.dKsum_seg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:48:37.840703+00:00
-- url     : https://prove2.me/submissions/d0f49f96-2bae-4c53-9f8b-00714b7ac84b

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_3d.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXCnt
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_91.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSum
import Theorems.hex_04.hex_7d.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_change_count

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
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X} (L : LvDat C0 CE1 CE2 mu X β)
  (j : Fin (numSeg X.TT)) (y : Tx X.m (L.LL j))
namespace Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
theorem _root_.solution (h : Col.PH (L.LL j).vec (L.LL j).deg y.1.1.mu (nuS C0 CE1 CE2 mu X β j))
    (i : Fin (2 * segS X.TT j + 1)) :
    ∑ c ∈ colsS C0 CE1 CE2 mu X β j y.1.1.mu, dKS X j y.1.1.mu c i = (L.LL j).deg i := by
  have hsub : colRange y.1.1.mu ⊆ colsS C0 CE1 CE2 mu X β j y.1.1.mu := by
    unfold colsS
    exact Finset.subset_union_left
  refine Eq.trans ?_ (change_count h _ hsub i)
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold dKS
  by_cases e : colH (y.1.1.mu i.castSucc) c = colH (y.1.1.mu i.succ) c
  · rw [if_pos e, if_neg (not_not.2 e)]
  · rw [if_neg e, if_pos e]
end Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
