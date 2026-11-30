-- Prove2me | solution 1 for GlobalTheory.DepthRadii.agree_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:27:54.013331+00:00
-- url     : https://prove2.me/submissions/640c8f7f-dc2d-47e3-80a2-321120b40678

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
import Theorems.hex_61.hex_37.Thm_GlobalTheory_DepthRadii_agree_mul
import Theorems.hex_8f.hex_fb.Thm_GlobalTheory_DepthRadii_agree_pow_succ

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
    (hg0' : constantCoeff g' = 0) (hg : Agree D g g') {N : ℕ} (hN : 2 ≤ N) :
    Agree (D + 1) (g ^ N) (g' ^ N) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 + 1 := ⟨N - 2, by omega⟩
  rw [pow_succ g (k + 1), pow_succ g' (k + 1)]
  exact agree_mul (by rw [map_pow, hg0, zero_pow (Nat.succ_ne_zero k)])
    (by rw [map_pow, hg0', zero_pow (Nat.succ_ne_zero k)]) hg0 hg0' (agree_pow_succ hg0 hg0' hg k) hg
end GlobalTheory.DepthRadii
