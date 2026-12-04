-- Prove2me | solution 1 for Formalism.L2.KerInert.ModelP.vc_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:55:51.680426+00:00
-- url     : https://prove2.me/submissions/64e9fc1f-ddc1-4e2a-9fb5-7e7378f18ea3

import Mathlib
import Definitions.hex_d6.hex_2d.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementModel
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_b1.hex_05.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Points
import Definitions.hex_2a.hex_6e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveEndoAll
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_12.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FormalGroupLawFirstHalfHolds
import Definitions.hex_b3.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupCommon_ExpLog
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneWittExistsOf
import Theorems.hex_7b.hex_f5.Thm_Formalism_L2_KerInert_ModelP_norm_two_three
import Theorems.hex_77.hex_d9.Thm_Formalism_L2_KerInert_ModelP_nadd
import Theorems.hex_4d.hex_1d.Thm_Formalism_L2_KerInert_ModelP_nneg
import Theorems.hex_0a.hex_7d.Thm_Formalism_L2_KerInert_ModelP_nmul
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_67.hex_1d.Thm_Formalism_MainNotions_ShortIntervalPrimes_zero_ne_one
import Theorems.hex_00.hex_8e.Thm_PI_RayBoundIQW_HData_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ModelP
open NumberField Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.ModelP
theorem _root_.solution (h5 : 5 ≤ p) (W : WeierstrassCurve ℂ_[p]) (j1 : ‖W.a₁‖ ≤ 1) (j2 : ‖W.a₂‖ ≤ 1) (j3 : ‖W.a₃‖ ≤ 1)
    (hΔ0 : ‖W.Δ‖ = 1) (C : WeierstrassCurve.VariableChange ℂ_[p]) (i1 : ‖(C • W).a₁‖ ≤ 1)
    (i2 : ‖(C • W).a₂‖ ≤ 1) (i3 : ‖(C • W).a₃‖ ≤ 1) (hΔ : ‖(C • W).Δ‖ = 1) :
    ‖((C.u : ℂ_[p]ˣ) : ℂ_[p])‖ = 1 ∧ ‖((C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])‖ = 1 ∧ ‖C.r‖ ≤ 1 ∧ ‖C.s‖ ≤ 1 ∧ ‖C.t‖ ≤ 1 := by
  obtain ⟨t2, t3⟩ := norm_two_three (p := p) h5
  rw [WeierstrassCurve.variableChange_Δ, norm_mul, norm_pow, hΔ0, mul_one] at hΔ
  have hui : ‖((C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 hΔ
  have e : ((C.u : ℂ_[p]ˣ) : ℂ_[p]) * ((C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) = 1 := Units.mul_inv C.u
  have hu : ‖((C.u : ℂ_[p]ˣ) : ℂ_[p])‖ = 1 := by
    have := congrArg norm e
    rwa [norm_mul, hui, mul_one, norm_one] at this
  have h2 : (2 : ℂ_[p]) ≠ 0 := by intro h; rw [h, norm_zero] at t2; exact zero_ne_one t2
  have h3 : (3 : ℂ_[p]) ≠ 0 := by intro h; rw [h, norm_zero] at t3; exact zero_ne_one t3
  set U : ℂ_[p] := ((C.u : ℂ_[p]ˣ) : ℂ_[p]) with hU
  set Ui : ℂ_[p] := ((C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) with hUi
  have es' : U * (C • W).a₁ - W.a₁ = 2 * C.s := by
    rw [WeierstrassCurve.variableChange_a₁]
    linear_combination (W.a₁ + 2 * C.s) * e
  have hs : ‖C.s‖ ≤ 1 := by
    have es : C.s = (U * (C • W).a₁ - W.a₁) / 2 := by rw [eq_div_iff h2, es']; ring
    rw [es, norm_div, t2, div_one, sub_eq_add_neg]
    exact nadd (nmul hu.le i1) (nneg j1)
  have et' : U ^ 3 * (C • W).a₃ - W.a₃ - C.r * W.a₁ = 2 * C.t := by
    rw [WeierstrassCurve.variableChange_a₃]
    linear_combination ((W.a₃ + C.r * W.a₁ + 2 * C.t) * ((U * Ui) ^ 2 + U * Ui + 1)) * e
  have er' : U ^ 2 * (C • W).a₂ - W.a₂ + C.s * W.a₁ + C.s ^ 2 = 3 * C.r := by
    rw [WeierstrassCurve.variableChange_a₂]
    linear_combination ((W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * (U * Ui + 1)) * e
  have hr : ‖C.r‖ ≤ 1 := by
    have er : C.r = (U ^ 2 * (C • W).a₂ - W.a₂ + C.s * W.a₁ + C.s ^ 2) / 3 := by rw [eq_div_iff h3, er']; ring
    rw [er, norm_div, t3, div_one, sub_eq_add_neg]
    refine nadd (nadd (nadd (nmul ?_ i2) (nneg j2)) (nmul hs j1)) ?_
    · rw [norm_pow, hu, one_pow]
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hs
  have ht : ‖C.t‖ ≤ 1 := by
    have et : C.t = (U ^ 3 * (C • W).a₃ - W.a₃ - C.r * W.a₁) / 2 := by rw [eq_div_iff h2, et']; ring
    rw [et, norm_div, t2, div_one, sub_eq_add_neg, sub_eq_add_neg]
    refine nadd (nadd (nmul ?_ i3) (nneg j3)) (nneg (nmul hr j1))
    rw [norm_pow, hu, one_pow]
  exact ⟨hu, hui, hr, hs, ht⟩
end Formalism.L2.KerInert.ModelP
