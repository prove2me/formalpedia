-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_bilinear_extended_b16cf61456db
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:57:54.877049+00:00
-- url     : https://prove2.me/submissions/c47e8d0b-ac86-4419-8444-324c10c27a5b

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_8f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreConstantClosedForm
import Theorems.hex_db.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_term_eq_979a1c7d871d
import Theorems.hex_64.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_expand_b16b137fd409
import Theorems.hex_ea.hex_24.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_squareMean_eq_4e7207461a9c
import Theorems.hex_31.hex_73.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_doublyCentred_eq_86394532ecec
import Theorems.hex_29.hex_78.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_intervalIntegrable_ratio_331a6a903c9c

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
      -(1 / 2) * squareMean g - (1 / 4) * ∫ c in (-1 : ℝ)..1, doublyCentred g c / (1 - c ^ 2) := by
  rw [integral_expand h0, squareMean_eq]
  simp_rw [term_eq h0, doublyCentred_eq, Finset.sum_div]
  rw [intervalIntegral.integral_finsetSum (fun d _ => by
    convert (intervalIntegrable_ratio (d 0) (d 1)).const_mul (g.coeff d) using 1
    funext c
    ring)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp_rw [mul_div_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring
end GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
