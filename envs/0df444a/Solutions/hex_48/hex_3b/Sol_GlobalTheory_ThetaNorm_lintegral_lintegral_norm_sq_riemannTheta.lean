-- Prove2me | solution 1 for GlobalTheory.ThetaNorm.lintegral_lintegral_norm_sq_riemannTheta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:03:39.696137+00:00
-- url     : https://prove2.me/submissions/647fb8fa-5767-4096-a1e9-e5c91626f2e3

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_87.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UnfoldZn
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_12.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_NormSqRiemannThetaMulExpPeriodic
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Theorems.hex_38.hex_12.Thm_GlobalTheory_ThetaNorm_lintegral_exp_neg_quadratic
import Theorems.hex_3b.hex_a4.Thm_GlobalTheory_ThetaNorm_hasSum_integral_norm_sq_riemannTheta
import Theorems.hex_d6.hex_f2.Thm_GlobalTheory_ThetaNorm_norm_sq_riemannThetaTerm_mul_exp
import Theorems.hex_64.hex_78.Thm_GlobalTheory_continuousOn_riemannTheta
import Theorems.hex_42.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_I2_unfold_Zn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix MeasureTheory
open scoped Real MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.ThetaNorm
namespace GlobalTheory.ThetaNorm
theorem _root_.solution {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : IsSiegel τ) (a b : Fin g → ℝ) :
    ∫⁻ y in Set.univ.pi fun _ : Fin g => Set.Ico (0 : ℝ) 1,
      ∫⁻ x in Set.univ.pi fun _ : Fin g => Set.Ico (0 : ℝ) 1, ENNReal.ofReal
        (‖riemannTheta a b τ ((fun i => (x i : ℂ)) + τ *ᵥ fun i => (y i : ℂ))‖ ^ 2 *
          Real.exp (-2 * π * (y ⬝ᵥ τ.map Complex.im *ᵥ y))) =
      ENNReal.ofReal (Real.sqrt (2 ^ g * (τ.map Complex.im).det))⁻¹ := by
  have hθ : Continuous (riemannTheta a b τ) :=
    (continuousOn_riemannTheta a b).comp_continuous (f := fun v => (v, τ)) (by fun_prop)
      fun v => ⟨trivial, h⟩
  have hbox : (Set.univ.pi fun _ : Fin g => Set.Ico (0 : ℝ) 1) =ᵐ[volume] Set.Icc 0 1 :=
    Measure.univ_pi_Ico_ae_eq_Icc (f := (0 : Fin g → ℝ)) (g := 1)
  set G : (Fin g → ℝ) → ENNReal := fun y =>
    ENNReal.ofReal (Real.exp (-2 * π * ((y + a) ⬝ᵥ τ.map Complex.im *ᵥ (y + a)))) with hG
  have hGm : Measurable G := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    simp only [dotProduct, mulVec]
    fun_prop
  have hin (y : Fin g → ℝ) :
      ∫⁻ x in Set.univ.pi fun _ : Fin g => Set.Ico (0 : ℝ) 1, ENNReal.ofReal
        (‖riemannTheta a b τ ((fun i => (x i : ℂ)) + τ *ᵥ fun i => (y i : ℂ))‖ ^ 2 *
          Real.exp (-2 * π * (y ⬝ᵥ τ.map Complex.im *ᵥ y))) =
      ∑' n : Fin g → ℤ, G (y + fun i => (n i : ℝ)) := by
    have hs := (hasSum_integral_norm_sq_riemannTheta h a b (τ *ᵥ fun i => (y i : ℂ))).mul_right
      (Real.exp (-2 * π * (y ⬝ᵥ τ.map Complex.im *ᵥ y)))
    simp only [norm_sq_riemannThetaTerm_mul_exp h.isSymm] at hs
    rw [setLIntegral_congr hbox, ← ofReal_integral_eq_lintegral_ofReal
      (Continuous.integrableOn_Icc (by fun_prop))
      (Filter.Eventually.of_forall fun x => by positivity), integral_mul_const]
    simp only [add_comm _ (τ *ᵥ _)]
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => (Real.exp_pos _).le) hs.summable]
  simp only [hin]
  have hc : ReciprocityTheory.ChartRestriction.G.I2.cubeIco (Fin g) = Set.univ.pi fun _ : Fin g => Set.Ico (0 : ℝ) 1 := by
    ext; simp [ReciprocityTheory.ChartRestriction.G.I2.cubeIco]
  rw [lintegral_tsum (f := fun (n : Fin g → ℤ) y => G (y + fun i => (n i : ℝ)))
      fun n => (hGm.comp (measurable_add_const _)).aemeasurable, ← hc,
    ← ReciprocityTheory.ChartRestriction.G.I2.unfold_Zn G, ← lintegral_exp_neg_quadratic h.posDef]
  exact lintegral_add_right_eq_self
    (fun y => ENNReal.ofReal (Real.exp (-2 * π * (y ⬝ᵥ τ.map Complex.im *ᵥ y)))) a
end GlobalTheory.ThetaNorm
