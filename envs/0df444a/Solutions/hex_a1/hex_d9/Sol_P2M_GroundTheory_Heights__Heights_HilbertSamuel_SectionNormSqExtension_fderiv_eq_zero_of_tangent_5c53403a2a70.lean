-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_fderiv_eq_zero_of_tangent_5c53403a2a70
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T01:43:44.806756+00:00
-- url     : https://prove2.me/submissions/0fcce821-6540-4413-ae96-929920282dd4

import Mathlib
import Definitions.hex_17.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_ExistsFormOfMemChartRingZ
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
import Theorems.hex_5e.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_fderiv_eval_apply_30b6aa9136d2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
theorem _root_.solution {I : Ideal (MvPolynomial J ℤ)} {z w : J → ℂ}
    (h : IsConeTangent (Int.castRingHom ℂ) I z w) {f : MvPolynomial J ℤ} (hf : f ∈ I) :
    fderiv ℂ (fun y => eval y (map (Int.castRingHom ℂ) f)) z w = 0 := by
  rw [fderiv_eval_apply]
  exact h f hf
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
