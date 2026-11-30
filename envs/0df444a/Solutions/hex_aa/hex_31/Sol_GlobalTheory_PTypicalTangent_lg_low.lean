-- Prove2me | solution 1 for GlobalTheory.PTypicalTangent.lg_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:10:38.565207+00:00
-- url     : https://prove2.me/submissions/b973a1f3-99a9-40e9-bbe5-7b6323811130

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_ca.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtRescaleGood
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_31.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPTypicalTangent
import Theorems.hex_31.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Sh_pt_low_of_lin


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
theorem _root_.solution (G : LogFGL v d) (a : Fin d) :
    ∀ α : Fin d →₀ ℕ, α.degree ≤ 1 → coeff α (G.lg a - X a) = 0 := by
  intro α hα
  have := pt_low_of_lin (G.lg_const a) (fun s => if a = s then (1 : C) else 0)
    (fun s => G.lg_lin a s) α hα
  simpa [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq] using this
end GlobalTheory.PTypicalTangent
