-- Prove2me | solution 1 for GlobalTheory.FGDepth.DepthAdd.expAlong_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:38:00.385936+00:00
-- url     : https://prove2.me/submissions/9e5853d1-f2bc-4d5f-b005-ef40c599b950

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_c3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUnique
import Definitions.hex_3d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0EqSumOfSubset
import Definitions.hex_c0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDifferentialOperatorDepthEqIInfMonomiStatement
import Definitions.hex_82.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumns
import Theorems.hex_58.hex_9e.Thm_GlobalTheory_FGDepth_DepthAdd_hasSubst_of_constantCoeff_eq_zero
import Theorems.hex_cf.hex_96.Thm_GlobalTheory_FGDepth_DepthAdd_colLin_const
import Theorems.hex_a3.hex_f8.Thm_GlobalTheory_FGDepth_expOf_twoSided_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth
open GlobalTheory.FGDepth.DepthAdd
noncomputable section
variable {C : Type} [Field C] [CharZero C] {v : AddValuation C (WithTop ℝ)}
  {κ : Type} [Fintype κ] {d : κ → ℕ} (G : ∀ b, LogFGL v (d b)) {ι : κ → Type}
  [∀ b, Fintype (ι b)] (u : ∀ b, ι b → Fin (d b) → C)
namespace GlobalTheory.FGDepth.DepthAdd
theorem _root_.solution (x : Σ b, Fin (d b)) : constantCoeff (expAlong G u x) = 0 := by
  unfold expAlong
  exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_eq_zero (colLin_const u x.1))
    (colLin_const u x.1) ((expOf_twoSided_unique C v (d x.1) (G x.1)).1.1 x.2)
end GlobalTheory.FGDepth.DepthAdd
