-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_rename_dropPhi_a5027e19d640
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:28:14.417636+00:00
-- url     : https://prove2.me/submissions/e34facfb-5fce-4e45-948d-b558ae6433b1

import Mathlib
import Definitions.hex_b7.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutPreimage
import Definitions.hex_4e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutLiesOver
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_8b.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwistedDualGensExpress
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutPreimage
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor SegreFlagCutChartSection
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutPreimage
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {O : Type} [CommRing O]
  {M M' : ℕ}
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutPreimage
theorem _root_.solution (p : Σ o, bundleIdx (bundleIdx ι M) M' o) (hp : p.1 ≠ some none) :
    rename (FieldNumbers.blockIncl secondFactorBlocks (bundleIdx (bundleIdx ι M) M'))
      (aeval (dropPhi (ι := ι) (M := M) (M' := M') O) (X p : MRing (bundleIdx (bundleIdx ι M) M') O)) =
        (X p : MRing (bundleIdx (bundleIdx ι M) M') O) := by
  rcases p with ⟨_ | _ | k, j⟩
  · rw [aeval_X]
    simp only [dropPhi, rename_X]
    rfl
  · exact absurd rfl hp
  · rw [aeval_X]
    simp only [dropPhi, rename_X]
    rfl
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutPreimage
