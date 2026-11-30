-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_expand_b16b137fd409
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:31:32.523636+00:00
-- url     : https://prove2.me/submissions/4999ec10-4927-415b-9570-7e3673426c69

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_8f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreConstantClosedForm
import Theorems.hex_e6.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_eval_two_f84f798d189e
import Theorems.hex_44.hex_27.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integrable_term_92ece38b2603

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
namespace GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
theorem _root_.solution (h0 : ZonalBilinearFormula.Statement) (g : MvPolynomial (Fin 2) ℝ) :
    ∫ p, kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ * eval ![height p.1, height p.2] g ∂pairMeasure =
      ∑ d ∈ g.support, g.coeff d * ∫ p, kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ *
        (height p.1 ^ d 0 * height p.2 ^ d 1) ∂pairMeasure := by
  have hfun : (fun p : Sphere2 × Sphere2 =>
      kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ * eval ![height p.1, height p.2] g) =
      fun p => ∑ d ∈ g.support, g.coeff d * (kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ *
        (height p.1 ^ d 0 * height p.2 ^ d 1)) := by
    funext p
    rw [eval_two, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hfun, integral_finsetSum _ (fun d _ => (integrable_term h0 _ _).const_mul (g.coeff d))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_const_mul]
end GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
