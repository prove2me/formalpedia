-- Prove2me | solution 1 for GlobalTheory.DepthRadii.agree_pow_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:36:30.542028+00:00
-- url     : https://prove2.me/submissions/f259f44c-4c43-44ed-9fe1-5d344235e6ec

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
import Theorems.hex_2b.hex_6d.Thm_GlobalTheory_DepthRadii_agree_mono
import Theorems.hex_61.hex_37.Thm_GlobalTheory_DepthRadii_agree_mul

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
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {M : ℕ} {ρ : Fin M → ℝ}
namespace GlobalTheory.DepthRadii
theorem _root_.solution {D : ℕ} {g g' : MvPowerSeries (Fin M) C} (hg0 : constantCoeff g = 0)
    (hg0' : constantCoeff g' = 0) (hg : Agree D g g') (k : ℕ) :
    Agree D (g ^ (k + 1)) (g' ^ (k + 1)) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    rw [pow_succ g (k + 1), pow_succ g' (k + 1)]
    refine agree_mono (agree_mul ?_ ?_ hg0 hg0' ih hg) (Nat.le_succ D)
    · rw [map_pow, hg0, zero_pow (Nat.succ_ne_zero k)]
    · rw [map_pow, hg0', zero_pow (Nat.succ_ne_zero k)]
end GlobalTheory.DepthRadii
