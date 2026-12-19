-- Prove2me | solution 1 for CVQKD.Discrete.marginal_support
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:18:52.552294+00:00
-- url     : https://prove2.me/submissions/25598193-f349-470b-a8b6-b3ccd643fb18

import Definitions.hex_8a.hex_d7.Def_CVQKD_Discrete_Matching_Leakage
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete

open CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
variable {n m t l : ℕ} {q : Quantization}
open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace H] [CompleteSpace G]
variable {X I : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Conditional amplitudes have no component in a fixed null direction
of the averaged density, outside a null set of records. -/
private theorem marginal_null (A : X → G →L[ℂ] H)
    {B : X → H →L[ℂ] H} (hi : Integrable B μ)
    (he : ∀ᵐ y ∂μ, B y = A y ∘L adjoint (A y))
    (u : H) (hu : (∫ y, B y ∂μ) u = 0) :
    ∀ᵐ y ∂μ, adjoint (A y) u = 0 := by
  let L : (H →L[ℂ] H) →L[ℝ] ℝ :=
    Complex.reCLM.comp (((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H u)).restrictScalars ℝ)
  have heq : (fun y => L (B y)) =ᵐ[μ] (fun y => ‖adjoint (A y) u‖^2) := by
    filter_upwards [he] with y hy
    change (inner ℂ u (B y u)).re = _
    rw [hy,comp_apply,← adjoint_inner_left,inner_self_eq_norm_sq_to_K]
    change ((‖adjoint (A y) u‖ : ℂ)^2).re = _
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  have hi' : Integrable (fun y => ‖adjoint (A y) u‖^2) μ := (L.integrable_comp hi).congr heq
  have hz : (∫ y, ‖adjoint (A y) u‖^2 ∂μ) = 0 := by
    rw [← integral_congr_ae heq,L.integral_comp_comm hi]
    change (inner ℂ u ((∫ y, B y ∂μ) u)).re = 0
    rw [hu,inner_zero_right,Complex.zero_re]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi').mp hz]
    with y hy
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy)
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD
open CVQKD.Discrete
open CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
variable {n m t l : ℕ} {q : Quantization}
open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace H] [CompleteSpace G]
variable {X I : Type*} [MeasurableSpace X] {μ : Measure X}

theorem solution [SeparableSpace H] [Countable I]
    (A : X → G →L[ℂ] H) {ρ : X → HermitianTC H} (hi : Integrable ρ μ)
    (hp : ∀ᵐ y ∂μ, Positive (ρ y))
    (he : ∀ᵐ y ∂μ, operator (ρ y) = A y ∘L adjoint (A y))
    {R : ℝ} (hR : 0 < R) (u : I → H) :
    ∀ᵐ y ∂μ, ∀ i, (R • operator (densityIntegral ρ μ)) (u i) = 0 →
      ∀ v : G, inner ℂ (u i) (A y v) = 0 := by
  rw [ae_all_iff]
  intro i
  by_cases hn : (R • operator (densityIntegral ρ μ)) (u i) = 0
  · rw [smul_apply,smul_eq_zero,densityIntegral_operator hi hp] at hn
    filter_upwards [marginal_null A (ambient_integrable hi) he (u i)
      (hn.resolve_left hR.ne')] with y hy
    intro _ v
    rw [← adjoint_inner_left,hy,inner_zero_left]
  · exact Eventually.of_forall fun _ h => (hn h).elim
