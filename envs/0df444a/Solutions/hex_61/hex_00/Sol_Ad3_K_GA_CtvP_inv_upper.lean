-- Prove2me | solution 1 for Ad3.K.GA.CtvP.inv_upper
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T09:51:27.905367+00:00
-- url     : https://prove2.me/submissions/0ffaf439-7eb3-4930-8120-1cd90d91d30b

import Definitions.hex_05.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_HeisenbergLowerCommuteMiddle
import Definitions.hex_e3.hex_d5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_InverseLowerLeftNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing Classical
open Ad3 Ad3.K Ad3.K.GA Ad3.K.GA.CtvP
variable {K : Type} [Field K] [NumberField K]
open Ad3.K.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap K 𝔸[K]
theorem solution (γ : GL (Fin 2) K) (h10 : γ.val 1 0 = 0) :
    (γ⁻¹).val 1 0 = 0 ∧ (γ⁻¹).val 0 0 * γ.val 0 0 = 1 := by
  have hmul : (γ⁻¹).val * γ.val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hd : γ.val.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det γ.val).mp γ.isUnit)
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
  have h00 : γ.val 0 0 ≠ 0 := (mul_ne_zero_iff.mp hd).1
  have h1 : (γ⁻¹).val 1 0 * γ.val 0 0 + (γ⁻¹).val 1 1 * γ.val 1 0 = 0 := by
    have := congr_fun (congr_fun hmul 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using this
  have h2 : (γ⁻¹).val 0 0 * γ.val 0 0 + (γ⁻¹).val 0 1 * γ.val 1 0 = 1 := by
    have := congr_fun (congr_fun hmul 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using this
  rw [h10, mul_zero, add_zero] at h1 h2
  exact ⟨(mul_eq_zero.mp h1).resolve_right h00, h2⟩
