-- Prove2me | solution 1 for GlobalTheory.LowU.one_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:29:00.163021+00:00
-- url     : https://prove2.me/submissions/6ad1b71d-eccb-489d-a5cb-f56be0a4274f

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.LowU
noncomputable section
variable {C : Type} [Field C]
namespace GlobalTheory.LowU
theorem _root_.solution (v : AddValuation C (WithTop ℝ)) {i : ℕ} (a b : Fin i) :
    IsIntV v ((1 : Matrix (Fin i) (Fin i) C) a b) := by
  show 0 ≤ v _
  by_cases h : a = b
  · subst h
    simp
  · simp [Matrix.one_apply_ne h]
end GlobalTheory.LowU
