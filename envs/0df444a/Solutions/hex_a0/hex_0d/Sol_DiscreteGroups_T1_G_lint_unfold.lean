-- Prove2me | solution 1 for DiscreteGroups.T1.G.lint_unfold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:19:05.461974+00:00
-- url     : https://prove2.me/submissions/32064d28-1dcd-4fcc-a22a-fb075996505b

import Definitions.hex_59.hex_d5.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiInvA
import Definitions.hex_fe.hex_28.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TsumEnormEq
import Theorems.hex_96.hex_06.Thm_DiscreteGroups_T1_G_tsum_enorm_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.BcB.E1
open scoped ENNReal Pointwise
set_option linter.unusedSimpArgs false
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
variable (X : Ctx)
namespace DiscreteGroups.T1.G
theorem _root_.solution (hb : KerBasic) {φ : X.G → ℂ} (hφ : Tst φ) {f : X.G → ℂ}
    (hinv : ∀ γ : X.Γ, ∀ y, f ((γ : X.G) * y) = f y) (hf : AEStronglyMeasurable f X.ν) (x : X.G) :
    ∑' γ : X.Γ, ∫⁻ y, ‖φ (x⁻¹ * (γ : X.G) * y) * f y‖ₑ ∂X.ν =
      ∫⁻ y, ‖ker X.Γ (fun w => ((‖φ w‖ : ℝ) : ℂ)) x y * f y‖ₑ ∂X.ν := by
  rw [← lintegral_tsum]
  · refine lintegral_congr fun y => ?_
    simp only [enorm_mul]
    rw [ENNReal.tsum_mul_right, tsum_enorm_eq X hb hφ x y]
  · intro γ
    exact ((hφ.1.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hf).enorm
end DiscreteGroups.T1.G
