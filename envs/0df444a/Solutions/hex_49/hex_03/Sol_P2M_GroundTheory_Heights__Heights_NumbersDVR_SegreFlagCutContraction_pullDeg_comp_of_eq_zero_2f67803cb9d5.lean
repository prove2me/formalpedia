-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutContraction_pullDeg_comp_of_eq_zero_2f67803cb9d5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T00:06:46.472428+00:00
-- url     : https://prove2.me/submissions/07d75cea-455d-43e8-9922-ef469946350e

import Mathlib
import Definitions.hex_4f.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutProjection
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_22.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutContraction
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutContraction
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutContraction
theorem _root_.solution {K K' : Type*} (j : K ↪ K') (b : K' → ℤ)
    (hb : ∀ o, o ∉ Set.range j → b o = 0) : FieldNumbers.pullDeg j (b ∘ j) = b := by
  funext o
  by_cases ho : ∃ a, j a = o
  · obtain ⟨a, rfl⟩ := ho
    exact j.injective.extend_apply (b ∘ j) 0 a
  · rw [FieldNumbers.pullDeg, Function.extend_apply' _ _ _ ho, Pi.zero_apply]
    exact (hb o (by simpa [Set.mem_range] using ho)).symm
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutContraction
