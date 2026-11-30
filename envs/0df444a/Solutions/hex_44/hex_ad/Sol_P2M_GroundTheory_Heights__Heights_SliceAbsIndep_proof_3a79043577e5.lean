-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceAbsIndep_proof_3a79043577e5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:47:40.963523+00:00
-- url     : https://prove2.me/submissions/4c41a142-fb99-43fc-b0a2-b6129538d90b

import Mathlib
import Definitions.hex_17.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceAbsIndep
import Definitions.hex_4f.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StConeSheetGramLintegral
import Definitions.hex_47.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Statements
import Definitions.hex_db.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConePolar
import Definitions.hex_9d.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConeChartGram
import Definitions.hex_b9.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeSheetArea
import Definitions.hex_01.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceAbsIndep
import Theorems.hex_e1.hex_03.Thm_P2M_GroundTheory_Heights__Heights_sheetSum_lintegral_eq_1723d2b27679
import Theorems.hex_7b.hex_be.Thm_P2M_GroundTheory_Heights__Heights_coordBall_mass_6af667653fce
import Theorems.hex_eb.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_le_of_ringKrullDim_quotient_ba1fbfb39ad7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix Metric Set ComplexSets
open scoped ENNReal
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace SliceAbsIndep
theorem _root_.solution (hL : ConeSheetGramLintegral.Statement) (hD : ConeDimOfChowForm.Statement) :
    SliceAbsIndep.Statement := by
  intro n e h J F ℓ ℓ' A A' w hJ hF hℓ hℓ' hA hA' hwm hw
  have hdim : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ J) = ((e + 1 + 1 : ℕ) : WithBot ℕ∞) :=
    hD ℂ n (e + 2) J F hJ hF
  have hpm : Continuous fun z : EuclideanSpace ℂ (Fin n) => h.pointOf z := by
    unfold HermNorm.pointOf
    exact continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _)
  have hFm : Measurable fun z : EuclideanSpace ℂ (Fin n) => ENNReal.ofReal
      ((ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator (fun z => |w (h.pointOf z)|) z) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp (hwm.comp hpm.measurable)).indicator measurableSet_ball)
  have hc0 : ENNReal.ofReal (Real.pi ^ (e + 1 + 1) / ((e + 1 + 1).factorial : ℝ)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hR : ∀ (ℓ : Fin n → ℂ) (A : Matrix (Fin (e + 1)) (Fin n) ℂ),
      (∫⁻ y, ∑ᶠ x ∈ ComplexSets.fibre (J ⊔ Ideal.span {linForm ℓ - 1}) A y, ∫⁻ t : ℂ,
        ENNReal.ofReal ((ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator (fun z => |w (h.pointOf z)|)
          (t • WithLp.toLp 2 ((h.matᵀ)⁻¹ *ᵥ sheetThrough (J ⊔ Ideal.span {linForm ℓ - 1}) A x y))) *
        ENNReal.ofReal (‖t‖ ^ (2 * (e + 1)) * gramVol (fun y' =>
          (h.matᵀ)⁻¹ *ᵥ sheetThrough (J ⊔ Ideal.span {linForm ℓ - 1}) A x y') y)) =
      ENNReal.ofReal (Real.pi ^ (e + 1 + 1) / ((e + 1 + 1).factorial : ℝ)) *
        ∫⁻ y, ENNReal.ofReal (chartAbsDens (J ⊔ Ideal.span {linForm ℓ - 1}) A w
          (fun _ x => Real.log (h.dualNorm x)) y) := fun ℓ A => by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun y => sheetSum_lintegral_eq h J ℓ A w hw y
  have k1 := (hL n (e + 1) h J ℓ A _ hJ hdim hℓ hA hFm).2
  have k2 := (hL n (e + 1) h J ℓ' A' _ hJ hdim hℓ' hA' hFm).2
  rw [hR] at k1 k2
  obtain ⟨hM0, hMtop⟩ := coordBall_mass (n := n) (m := e + 1 + 1) (le_of_ringKrullDim_quotient J hdim)
  have key := k1.symm.trans k2
  rwa [ENNReal.mul_right_inj hM0.ne' hMtop.ne, ENNReal.mul_right_inj hc0 ENNReal.ofReal_ne_top] at key
end SliceAbsIndep
end GroundTheory.Heights₂.Heights
