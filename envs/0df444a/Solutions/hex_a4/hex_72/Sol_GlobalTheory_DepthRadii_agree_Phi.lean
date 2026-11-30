-- Prove2me | solution 1 for GlobalTheory.DepthRadii.agree_Phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:53:44.519192+00:00
-- url     : https://prove2.me/submissions/a203e945-6ce6-4d8c-88ff-ca8fd5992a05

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
import Theorems.hex_5b.hex_43.Thm_GlobalTheory_DepthRadii_agree_pow
import Theorems.hex_7d.hex_2d.Thm_GlobalTheory_DepthRadii_coeff_Phi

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
theorem _root_.solution {D : ℕ} {s s' : Fin d → MvPowerSeries (Fin M) C}
    (hs : ∀ b, constantCoeff (s b) = 0) (hs' : ∀ b, constantCoeff (s' b) = 0)
    (h : ∀ b, Agree D (s b) (s' b)) (b : Fin d) :
    Agree (D + 1) (Phi p c z s b) (Phi p c z s' b) := by
  intro α hα
  rw [coeff_Phi hc0, coeff_Phi hc0]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro a _
  have hN : 2 ≤ p ^ (n + 1) := le_trans (by omega) (le_self_pow (by omega) (Nat.succ_ne_zero n))
  rw [agree_pow (hs a) (hs' a) (h a) hN α hα]
end GlobalTheory.DepthRadii
