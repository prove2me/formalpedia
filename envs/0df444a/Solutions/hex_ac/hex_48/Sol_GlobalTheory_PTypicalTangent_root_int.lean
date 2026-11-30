-- Prove2me | solution 1 for GlobalTheory.PTypicalTangent.root_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:30:48.611998+00:00
-- url     : https://prove2.me/submissions/1f6c2f30-a688-4c5a-9089-dc482c9a56b8

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_ca.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtRescaleGood
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_31.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPTypicalTangent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PTypicalTangent
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open Classical
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
namespace GlobalTheory.PTypicalTangent
theorem _root_.solution {ζ : C} {l : ℕ} (hl : l ≠ 0) (hζ : ζ ^ l = 1) (j : ℕ) :
    ζ ^ j ∈ ptIntSub v := by
  have h1 : (ζ ^ j) ^ l = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  show 0 ≤ v (ζ ^ j)
  rw [v_eq_zero_of_pow_eq_one hl h1]
end GlobalTheory.PTypicalTangent
