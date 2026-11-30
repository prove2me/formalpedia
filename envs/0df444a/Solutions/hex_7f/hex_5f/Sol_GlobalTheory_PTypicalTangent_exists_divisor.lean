-- Prove2me | solution 1 for GlobalTheory.PTypicalTangent.exists_divisor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:10:34.012664+00:00
-- url     : https://prove2.me/submissions/40ebc80f-049b-4713-bab2-fd26dcfff380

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
theorem _root_.solution {p m : ℕ} (hp : p.Prime) (hm0 : m ≠ 0) (hm : ∀ n, m ≠ p ^ n) :
    ∃ l, 2 ≤ l ∧ ¬ p ∣ l ∧ l ∣ m := by
  obtain ⟨e, l, hl, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
  refine ⟨l, ?_, hl, Dvd.intro_left _ rfl⟩
  rcases l with _ | _ | l
  · simp at hl
  · exact absurd (by simp) (hm e)
  · omega
end GlobalTheory.PTypicalTangent
