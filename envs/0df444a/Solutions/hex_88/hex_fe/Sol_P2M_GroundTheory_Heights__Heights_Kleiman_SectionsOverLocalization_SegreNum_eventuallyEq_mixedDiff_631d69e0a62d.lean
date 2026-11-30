-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_eventuallyEq_mixedDiff_631d69e0a62d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:44:46.66906+00:00
-- url     : https://prove2.me/submissions/9b370ea4-ff80-4b4b-85a5-260190a3b7f5

import Mathlib
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial Filter
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
theorem _root_.solution {K' : Type} {n : ℕ} (bs : Fin n → K' → ℤ) {h₁ h₂ : (K' → ℤ) → ℤ}
    (h : h₁ =ᶠ[atTop] h₂) : NumbersDVR.mixedDiff bs h₁ =ᶠ[atTop] NumbersDVR.mixedDiff bs h₂ := by
  unfold NumbersDVR.mixedDiff
  generalize List.ofFn bs = l
  induction l with
  | nil => exact h
  | cons b l ih =>
    simp only [List.foldr_cons]
    have ht : Tendsto (fun m : K' → ℤ => m - b) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro c
      exact ⟨c + b, fun a ha => by simpa using sub_le_sub_right ha b⟩
    filter_upwards [ih, ht.eventually ih] with m h1 h2
    simp only [NumbersDVR.diffStep, h1, h2]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
