-- Prove2me | solution 1 for GlobalTheory.DepthRadii.agree_iterT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:26:11.258193+00:00
-- url     : https://prove2.me/submissions/4313626b-3873-4e67-88af-ca2f30e2b9de

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
import Theorems.hex_da.hex_ca.Thm_GlobalTheory_DepthRadii_const_iterT
import Theorems.hex_a4.hex_72.Thm_GlobalTheory_DepthRadii_agree_Phi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthRadii
noncomputable section
variable {C : Type} [Field C] {d M : ℕ}
variable {p : ℕ} {c : Fin d → ℕ → Fin d → C} {z : Fin d → MvPowerSeries (Fin M) C}
  (hp : 3 ≤ p) (hc0 : ∀ a, c a 0 = Pi.single a 1)
  (hz : ∀ b (α : Fin M →₀ ℕ), Finsupp.degree α ≠ 1 → coeff α (z b) = 0)
include hc0 hz
include hp
namespace GlobalTheory.DepthRadii
theorem _root_.solution (k : ℕ) (b : Fin d) :
    Agree k (iterT p c z k b) (iterT p c z (k + 1) b) := by
  induction k generalizing b with
  | zero => intro α hα; exact absurd hα (Nat.not_lt_zero _)
  | succ k ih =>
    exact agree_Phi hp hc0 hz (const_iterT hc0 hz k) (const_iterT hc0 hz (k + 1)) ih b
end GlobalTheory.DepthRadii
