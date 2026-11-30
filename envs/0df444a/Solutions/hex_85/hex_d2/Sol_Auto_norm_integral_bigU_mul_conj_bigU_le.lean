-- Prove2me | solution 1 for Auto.norm_integral_bigU_mul_conj_bigU_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:20:40.030651+00:00
-- url     : https://prove2.me/submissions/76177be1-4885-4fdb-b93d-d99c8bba3625

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_68.hex_e0.Thm_Auto_integrable_normSq_bigU
public import Theorems.hex_e0.hex_5b.Thm_Auto_psiL1_nonneg
public import Theorems.hex_e8.hex_84.Thm_Auto_aestronglyMeasurable_bigU
public import Theorems.hex_81.hex_48.Thm_Auto_nrm2_bigU_le
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_74.hex_6f.Thm_Auto_integrable_mul_of_sq
public import Theorems.hex_fe.hex_46.Thm_Auto_integral_mul_le_nrm2
public import Theorems.hex_dc.hex_10.Thm_Auto_nrm2_nonneg
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self


attribute [local simp] Auto.psiScaled_apply

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open MeasureTheory
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
namespace Auto
theorem _root_.solution {M : ℕ} {μ : Measure α} {f : Fin M → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) (h29 : ExtraCancellation μ f) (s s' : ℕ) :
    ‖∫ x, bigU f s x * conj (bigU f s' x) ∂μ‖ ≤ (2 * psiL1 * nrmS μ f ^ 2) ^ 2 := by
  have hm1 := aestronglyMeasurable_bigU hf.memLp s
  have hm2 := aestronglyMeasurable_bigU hf.memLp s'
  have hs1 := integrable_normSq_bigU hf.memLp s
  have hs2 := integrable_normSq_bigU hf.memLp s'
  have hprod : Integrable (fun x ↦ ‖bigU f s x‖ * ‖bigU f s' x‖) μ :=
    integrable_mul_of_sq hs1 hs2 (hm1.norm.mul hm2.norm)
  have h1 : ‖∫ x, bigU f s x * conj (bigU f s' x) ∂μ‖
      ≤ ∫ x, ‖bigU f s x‖ * ‖bigU f s' x‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only []
    rw [norm_mul, RCLike.norm_conj]
  refine h1.trans ((integral_mul_le_nrm2 hs1 hs2 hprod).trans ?_)
  have hb1 := nrm2_bigU_le hf h29 s
  have hb2 := nrm2_bigU_le hf h29 s'
  have hBnn : (0:ℝ) ≤ 2 * psiL1 * nrmS μ f ^ 2 := by
    have := psiL1_nonneg
    have := sq_nonneg (nrmS μ f)
    nlinarith
  nlinarith [nrm2_nonneg μ (fun x ↦ ‖bigU f s x‖), nrm2_nonneg μ (fun x ↦ ‖bigU f s' x‖)]
end Auto
