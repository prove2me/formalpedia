-- Prove2me | solution 1 for GlobalTheory.DepthRadii.ordGe_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:39:42.45313+00:00
-- url     : https://prove2.me/submissions/9eb2dfb1-a1cd-4299-b299-b6799b7e6605

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
import Theorems.hex_cb.hex_fd.Thm_GlobalTheory_DepthRadii_ordGe_one
import Theorems.hex_4b.hex_fb.Thm_GlobalTheory_DepthRadii_ordGe_mul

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
theorem _root_.solution {g : MvPowerSeries (Fin M) C} {r : ℝ} (hg : OrdGe v ρ g r) (N : ℕ) :
    OrdGe v ρ (g ^ N) ((N : ℝ) * r) := by
  induction N with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact ordGe_one
  | succ N ih =>
    rw [pow_succ]
    have e : ((N + 1 : ℕ) : ℝ) * r = (N : ℝ) * r + r := by push_cast; ring
    rw [e]
    exact ordGe_mul ih hg
end GlobalTheory.DepthRadii
