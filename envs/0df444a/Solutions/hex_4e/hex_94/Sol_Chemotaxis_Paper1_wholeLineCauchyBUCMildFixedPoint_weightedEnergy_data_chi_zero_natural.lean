-- Prove2me | solution 1 for Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_weightedEnergy_data_chi_zero_natural
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:40:48.164019+00:00
-- url     : https://prove2.me/submissions/57bf8f79-e4b9-4be6-a3e1-b1b469dd47c4

import Definitions.hex_8a.hex_ff.Def_Chemotaxis_Paper1_Theorem12EnergyConstruction
import Definitions.hex_41.hex_f9.Def_Chemotaxis_Paper1_WavePositiveLeftEndpoint
import Definitions.hex_72.hex_88.Def_Chemotaxis_Paper1_WholeLineChemotaxisIBP
import Definitions.hex_a0.hex_3a.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityBoundedDriftRestart
import Definitions.hex_6f.hex_d9.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingContinuityNatural
import Definitions.hex_a5.hex_b6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingWindowNatural
import Definitions.hex_18.hex_60.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGradientCandidate
import Definitions.hex_88.hex_5c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityL2History
import Definitions.hex_ab.hex_b3.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityLinearSource
import Definitions.hex_9e.hex_98.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityNaturalPointwiseData
import Definitions.hex_2e.hex_f5.Def_Chemotaxis_Paper1_WholeLineWeightedRegularitySlice
import Mathlib
import Theorems.hex_fd.hex_46.Thm_Chemotaxis_Paper1_correctedRemainderIntegral_le_chi_zero
import Theorems.hex_30.hex_92.Thm_Chemotaxis_Paper1_exists_wholeLineCauchyBUCMildFixedPoint_time_sqrt_holder_positive_window
import Theorems.hex_d0.hex_bf.Thm_Chemotaxis_Paper1_exists_wholeLineCauchyBUCMildFixedPoint_weighted_population_H1_trajectory_data
import Theorems.hex_a3.hex_46.Thm_Chemotaxis_Paper1_weightedMovingHeatEta_history_local_prod_integrable_of_uniform_square_bound
import Theorems.hex_75.hex_52.Thm_Chemotaxis_Paper1_weightedMovingHeatFullGenerator_local_integrable_bound
import Theorems.hex_e0.hex_10.Thm_Chemotaxis_Paper1_weightedMovingHeatGeneratorKernel_convolution_add
import Theorems.hex_b2.hex_76.Thm_Chemotaxis_Paper1_weightedMovingHeatL2Generator_fullGeneratorCandidate_tendsto_sequence
import Theorems.hex_52.hex_2e.Thm_Chemotaxis_Paper1_weightedMovingHeatSlopeErrorSchurData_toCLM_eq
import Theorems.hex_14.hex_8f.Thm_Chemotaxis_Paper1_weightedPopulation_inner_spatialGenerator_eq
import Theorems.hex_37.hex_a1.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_drift_restart
import Theorems.hex_8a.hex_c7.Thm_Chemotaxis_Paper1_wholeLineCauchyFluxSourceTrajectory_deriv_time_holder_positive_window

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Generic whole-line IBP with explicitly supplied first and second derivative
fields.  The derivative assumptions are only required on the topological support
needed by Mathlib's improper IBP theorem. -/
theorem wholeLine_diffusion_ibp_decay_with_derivatives
    (φ φx φxx : ℝ → ℝ)
    (hφ_deriv : ∀ x ∈ tsupport φx, HasDerivAt φ (φx x) x)
    (hφx_deriv : ∀ x ∈ tsupport φ, HasDerivAt φx (φxx x) x)
    (h_lhs_int : Integrable (fun x : ℝ => φ x * φxx x))
    (h_energy_int : Integrable (fun x : ℝ => φx x * φx x))
    (h_decay_bot : Tendsto (fun x : ℝ => φ x * φx x) atBot (𝓝 0))
    (h_decay_top : Tendsto (fun x : ℝ => φ x * φx x) atTop (𝓝 0)) :
    (∫ x : ℝ, φ x * φxx x) = -∫ x : ℝ, φx x * φx x := by
  have hIBP := MeasureTheory.integral_mul_deriv_eq_deriv_mul
    (A := ℝ) (u := φ) (v := φx) (u' := φx) (v' := φxx)
    (a' := (0 : ℝ)) (b' := (0 : ℝ))
    hφ_deriv hφx_deriv
    (by simpa [Pi.mul_def] using h_lhs_int)
    (by simpa [Pi.mul_def] using h_energy_int)
    (by simpa [Pi.mul_def] using h_decay_bot)
    (by simpa [Pi.mul_def] using h_decay_top)
  simpa [Pi.mul_def] using hIBP
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
/-- Chemotaxis derivative expansion via product rule + V'' substitution.
For a traveling wave (U,V), the chemotaxis term `deriv (U^m · V')` admits
a closed-form expansion using `ode_V` (which gives V'' = V - U^γ)
and the product rule, provided U and V' are differentiable at x. -/
theorem wave_chemotaxis_deriv_expand
    (p : CMParams) {U V : ℝ → ℝ} {x : ℝ}
    (hU_diff : DifferentiableAt ℝ U x)
    (hVderiv_diff : DifferentiableAt ℝ (deriv V) x)
    (hU_nonneg : 0 ≤ U x)
    (hode_V : iteratedDeriv 2 V x = V x - (U x) ^ p.γ) :
    deriv (fun y => (U y) ^ p.m * deriv V y) x =
      deriv U x * p.m * (U x) ^ (p.m - 1) * deriv V x +
        (U x) ^ p.m * (V x - (U x) ^ p.γ) := by
  have _ := hU_nonneg
  have hU_pow_deriv : HasDerivAt (fun y => (U y) ^ p.m)
      (deriv U x * p.m * (U x) ^ (p.m - 1)) x :=
    hU_diff.hasDerivAt.rpow_const (Or.inr p.hm)
  have hiD2 : iteratedDeriv 2 V x = deriv (deriv V) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  have hV_deriv : HasDerivAt (deriv V) (V x - (U x) ^ p.γ) x := by
    have h : deriv (deriv V) x = V x - (U x) ^ p.γ := by
      rw [← hiD2]; exact hode_V
    exact hVderiv_diff.hasDerivAt.congr_deriv h
  have hprod := hU_pow_deriv.mul hV_deriv
  have hfun_eq :
      (fun y => (U y) ^ p.m * deriv V y) =
      (fun y => (U y) ^ p.m) * deriv V := by
    ext y; simp [Pi.mul_apply]
  rw [hfun_eq, hprod.deriv]
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
theorem continuous_reactionFun {a : ℝ} (ha : 0 ≤ a) :
    Continuous (reactionFun a) := by
  unfold reactionFun
  exact continuous_id.mul (continuous_const.sub
    (Real.continuous_rpow_const ha))
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
noncomputable section
namespace Chemotaxis.Paper1
theorem meanCoefficient_mul_sub (beta s r : ℝ) :
    meanCoefficient beta s r * (s - r) = s ^ beta - r ^ beta := by
  by_cases hsr : s = r
  · simp [meanCoefficient, hsr]
  · rw [meanCoefficient, if_neg hsr, div_mul_cancel₀]
    exact sub_ne_zero.mpr hsr
theorem meanA_mul_sub
    (beta : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t x : ℝ) :
    meanA beta u U t x * (u t x - U x) =
      (u t x) ^ beta - (U x) ^ beta :=
  meanCoefficient_mul_sub beta (u t x) (U x)
theorem chemFluxDifference_expansion_corrected
    (p : CMParams) (u v : ℝ → ℝ → ℝ) (U V : ℝ → ℝ)
    (t x : ℝ) (hu : 0 ≤ u t x) (hU : 0 ≤ U x) :
    (p.m * (u t x) ^ (p.m - 1) * deriv (u t) x * deriv (v t) x +
          (u t x) ^ p.m * (v t x - (u t x) ^ p.γ)) -
        (p.m * (U x) ^ (p.m - 1) * deriv U x * deriv V x +
          (U x) ^ p.m * (V x - (U x) ^ p.γ)) =
      fluxB1 p u v t x * (deriv (u t) x - deriv U x) +
        (fluxB2 p u v U t x +
            v t x * meanA p.m u U t x -
              meanA (p.m + p.γ) u U t x) * (u t x - U x) +
        fluxB3 p U x * (deriv (v t) x - deriv V x) +
        fluxB4 p U x * (v t x - V x) := by
  have hm1 := meanA_mul_sub (p.m - 1) u U t x
  have hm := meanA_mul_sub p.m u U t x
  have hmg := meanA_mul_sub (p.m + p.γ) u U t x
  have hupow : (u t x) ^ p.m * (u t x) ^ p.γ =
      (u t x) ^ (p.m + p.γ) :=
    (Real.rpow_add_of_nonneg hu
      (le_trans zero_le_one p.hm) (le_trans zero_le_one p.hγ)).symm
  have hUpow : (U x) ^ p.m * (U x) ^ p.γ =
      (U x) ^ (p.m + p.γ) :=
    (Real.rpow_add_of_nonneg hU
      (le_trans zero_le_one p.hm) (le_trans zero_le_one p.hγ)).symm
  unfold fluxB1 fluxB2 fluxB3 fluxB4
  linear_combination
    -(p.m * deriv (v t) x * deriv U x) * hm1 -
      v t x * hm + hmg - hupow + hUpow
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Product differentiation plus the elliptic equation realizes the
chemotactic flux derivative.  The `C¹/C²` assumptions are explicit because
the minimal `IsClassicalSolution` structure records only first spatial
differentiability. -/
theorem fluxDerivative_realization
    (p : CMParams) {f g : ℝ → ℝ} {x : ℝ}
    (hf1 : ContDiff ℝ 1 f) (hg2 : ContDiff ℝ 2 g)
    (hell : iteratedDeriv 2 g x - g x + (f x) ^ p.γ = 0) :
    deriv (fun y => (f y) ^ p.m * deriv g y) x =
      p.m * (f x) ^ (p.m - 1) * deriv f x * deriv g x +
        (f x) ^ p.m * (g x - (f x) ^ p.γ) := by
  have hf_diff : Differentiable ℝ f :=
    (contDiff_one_iff_deriv.mp hf1).1
  have hg2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) g := by
    have hsimpa := hg2
    exact hsimpa
  have hgd1 : ContDiff ℝ 1 (deriv g) :=
    (contDiff_succ_iff_deriv.mp hg2').2.2
  have hgd_diff : Differentiable ℝ (deriv g) :=
    (contDiff_one_iff_deriv.mp hgd1).1
  have hpow :
      HasDerivAt (fun y => (f y) ^ p.m)
        (deriv f x * p.m * (f x) ^ (p.m - 1)) x :=
    (hf_diff x).hasDerivAt.rpow_const (Or.inr p.hm)
  have hprod := hpow.mul (hgd_diff x).hasDerivAt
  have hiter : iteratedDeriv 2 g x = deriv (deriv g) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  have hsecond : deriv (deriv g) x = g x - (f x) ^ p.γ := by
    rw [hiter] at hell
    linarith
  have hfun :
      (fun y => (f y) ^ p.m * deriv g y) =
        (fun y => (f y) ^ p.m) * deriv g := by
    funext y
    rfl
  rw [hfun, hprod.deriv, hsecond]
  ring
/-- The dynamic co-moving flux realization supplied by classical elliptic
regularity at a fixed positive time. -/
theorem coMovingFluxDerivative_realization_of_classical
    (p : CMParams) {T c t x : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t)) :
    deriv
        (fun y => (coMovingPath c u t y) ^ p.m *
          deriv (coMovingPath c v t) y) x =
      p.m * (coMovingPath c u t x) ^ (p.m - 1) *
          deriv (coMovingPath c u t) x * deriv (coMovingPath c v t) x +
        (coMovingPath c u t x) ^ p.m *
          (coMovingPath c v t x - (coMovingPath c u t x) ^ p.γ) := by
  apply fluxDerivative_realization p hu1 hv2
  exact (hsol.shift_space (c * t)).pde_v t x ht0 htT
/-- The traveling-wave flux realization supplied by profile `C¹/C²`
regularity. -/
theorem waveFluxDerivative_realization
    (p : CMParams) {c x : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    deriv (fun y => (U y) ^ p.m * deriv V y) x =
      p.m * (U x) ^ (p.m - 1) * deriv U x * deriv V x +
        (U x) ^ p.m * (V x - (U x) ^ p.γ) :=
  fluxDerivative_realization p hU1 hV2 (hTW.ode_V x)
/-- The formal weighted first population derivative is the actual spatial
derivative. -/
theorem weightedPopulation_space_hasDerivAt
    {η t x : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu : DifferentiableAt ℝ (u t) x) (hU : DifferentiableAt ℝ U x) :
    HasDerivAt (weightedPopulation η u U t)
      (weightedPopulationX η u U t x) x := by
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (η * y))
      (η * Real.exp (η * x)) x := by
    simpa only [id_eq, mul_one, one_mul, mul_comm] using
      (((hasDerivAt_id x).const_mul η).exp)
  have hsub := hu.hasDerivAt.sub hU.hasDerivAt
  have hprod := hexp.mul hsub
  change HasDerivAt (fun y => Real.exp (η * y) * (u t y - U y))
    (η * (Real.exp (η * x) * (u t x - U x)) +
      Real.exp (η * x) * (deriv (u t) x - deriv U x)) x
  refine hprod.congr_deriv ?_
  simp only [Pi.sub_apply]
  ring
/-- The formal weighted second population derivative is the derivative of the
formal first derivative under explicit `C²` regularity. -/
theorem weightedPopulationX_space_hasDerivAt
    {η t x : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (u t)) (hU2 : ContDiff ℝ 2 U) :
    HasDerivAt (weightedPopulationX η u U t)
      (weightedPopulationXX η u U t x) x := by
  have hu1 : ContDiff ℝ 1 (u t) := hu2.of_le (by norm_num)
  have hU1 : ContDiff ℝ 1 U := hU2.of_le (by norm_num)
  have hW := weightedPopulation_space_hasDerivAt
    (η := η) (t := t) (x := x)
    ((contDiff_one_iff_deriv.mp hu1).1 x)
    ((contDiff_one_iff_deriv.mp hU1).1 x)
  have hu2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (u t) := by
    have hsimpa := hu2
    exact hsimpa
  have hU2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) U := by
    have hsimpa := hU2
    exact hsimpa
  have hud1 : ContDiff ℝ 1 (deriv (u t)) :=
    (contDiff_succ_iff_deriv.mp hu2').2.2
  have hUd1 : ContDiff ℝ 1 (deriv U) :=
    (contDiff_succ_iff_deriv.mp hU2').2.2
  have hdsub :=
    ((contDiff_one_iff_deriv.mp hud1).1 x).hasDerivAt.sub
      ((contDiff_one_iff_deriv.mp hUd1).1 x).hasDerivAt
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (η * y))
      (η * Real.exp (η * x)) x := by
    simpa only [id_eq, mul_one, one_mul, mul_comm] using
      (((hasDerivAt_id x).const_mul η).exp)
  have hsum := hW.const_mul η |>.add (hexp.mul hdsub)
  have huiter : iteratedDeriv 2 (u t) x = deriv (deriv (u t)) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  have hUiter : iteratedDeriv 2 U x = deriv (deriv U) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  convert hsum using 1 <;> (try rfl)
  · simp [weightedPopulationXX, weightedPopulationX,
      weightedPopulation, huiter, hUiter]
    ring
/-- Whole-line diffusion IBP for the actual weighted population perturbation,
with its formal first and second derivative fields now realized. -/
theorem weightedPopulation_diffusion_ibp
    {η t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (u t)) (hU2 : ContDiff ℝ 2 U)
    (hlhs : Integrable (fun x =>
      weightedPopulation η u U t x *
        weightedPopulationXX η u U t x))
    (hgrad : Integrable (fun x =>
      weightedPopulationX η u U t x *
        weightedPopulationX η u U t x))
    (hdecay_bot : Tendsto (fun x =>
      weightedPopulation η u U t x *
        weightedPopulationX η u U t x) atBot (𝓝 0))
    (hdecay_top : Tendsto (fun x =>
      weightedPopulation η u U t x *
        weightedPopulationX η u U t x) atTop (𝓝 0)) :
    (∫ x, weightedPopulation η u U t x *
        weightedPopulationXX η u U t x) =
      -∫ x, (weightedPopulationX η u U t x) ^ 2 := by
  have hu1 : ContDiff ℝ 1 (u t) := hu2.of_le (by norm_num)
  have hU1 : ContDiff ℝ 1 U := hU2.of_le (by norm_num)
  have hfirst : ∀ x,
      HasDerivAt (weightedPopulation η u U t)
        (weightedPopulationX η u U t x) x := by
    intro x
    exact weightedPopulation_space_hasDerivAt
      ((contDiff_one_iff_deriv.mp hu1).1 x)
      ((contDiff_one_iff_deriv.mp hU1).1 x)
  have hsecond : ∀ x,
      HasDerivAt (weightedPopulationX η u U t)
        (weightedPopulationXX η u U t x) x := by
    intro x
    exact weightedPopulationX_space_hasDerivAt hu2 hU2
  have hIBP :=
    _root_.Chemotaxis.Paper1.wholeLine_diffusion_ibp_decay_with_derivatives
      (weightedPopulation η u U t)
      (weightedPopulationX η u U t)
      (weightedPopulationXX η u U t)
      (fun x _ => hfirst x) (fun x _ => hsecond x)
      hlhs hgrad hdecay_bot hdecay_top
  simpa [pow_two] using hIBP
/-- The formal weighted material-time density is the genuine time derivative
of the weighted moving-frame perturbation under joint differentiability. -/
theorem weightedPopulation_time_hasDerivAt_of_joint
    {η c t x : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hjoint : HasFDerivAt
      (fun q : ℝ × ℝ => u q.1 q.2)
      (deriv (fun s => u s (x + c * t)) t •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv (u t) (x + c * t) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (t, x + c * t)) :
    HasDerivAt
      (fun s => weightedPopulation η (coMovingPath c u) U s x)
      (weightedPopulationT η (coMovingMaterialTime c u) t x) t := by
  have hmove := coMovingPath_hasDerivAt_of_joint
    (c := c) (t := t) (x := x) hjoint
  have hsub := hmove.sub_const (U x)
  have hmul := hsub.const_mul (Real.exp (η * x))
  simpa [weightedPopulation, weightedPopulationT] using hmul
/-- The corrected pointwise version of (5.19).  The input `hPDE` is the
population equation after the change to the moving coordinate; no spatial or
time chain rule is hidden in this algebraic theorem. -/
theorem weightedPerturbationEquation_corrected
    (p : CMParams) {η c t x : ℝ}
    {u v ut : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hu : 0 ≤ u t x)
    (hPDE : ut t x =
      iteratedDeriv 2 (u t) x + c * deriv (u t) x -
        p.χ * deriv (fun y => (u t y) ^ p.m * deriv (v t) y) x +
        u t x * (1 - (u t x) ^ p.α))
    (hflux_u :
      deriv (fun y => (u t y) ^ p.m * deriv (v t) y) x =
        p.m * (u t x) ^ (p.m - 1) * deriv (u t) x * deriv (v t) x +
          (u t x) ^ p.m * (v t x - (u t x) ^ p.γ))
    (hflux_U :
      deriv (fun y => (U y) ^ p.m * deriv V y) x =
        p.m * (U x) ^ (p.m - 1) * deriv U x * deriv V x +
          (U x) ^ p.m * (V x - (U x) ^ p.γ)) :
    weightedPopulationT η ut t x =
      weightedPopulationXX η u U t x +
        (c - 2 * η) * weightedPopulationX η u U t x +
        correctedJ2Coefficient p η c u v U t x *
          weightedPopulation η u U t x -
        p.χ * fluxB1 p u v t x *
          weightedPopulationX η u U t x -
        p.χ * fluxB3 p U x * weightedSignalX η v V t x +
        p.χ * (η * fluxB3 p U x - fluxB4 p U x) *
          weightedSignal η v V t x := by
  have hU0 : 0 ≤ U x := (hTW.U_pos x).le
  have hpow_u : u t x * (u t x) ^ p.α = (u t x) ^ (1 + p.α) := by
    rw [Real.rpow_add_of_nonneg hu zero_le_one (zero_le_one.trans p.hα),
      Real.rpow_one]
  have hpow_U : U x * (U x) ^ p.α = (U x) ^ (1 + p.α) := by
    rw [Real.rpow_add_of_nonneg hU0 zero_le_one (zero_le_one.trans p.hα),
      Real.rpow_one]
  have hreact :
      u t x * (1 - (u t x) ^ p.α) -
          U x * (1 - (U x) ^ p.α) =
        (1 - meanA (1 + p.α) u U t x) * (u t x - U x) := by
    have hA := meanA_mul_sub (1 + p.α) u U t x
    rw [show u t x * (1 - (u t x) ^ p.α) =
        u t x - u t x * (u t x) ^ p.α by ring,
      show U x * (1 - (U x) ^ p.α) =
        U x - U x * (U x) ^ p.α by ring,
      hpow_u, hpow_U]
    ring_nf at hA ⊢
    linarith
  have hflux :=
    chemFluxDifference_expansion_corrected p u v U V t x hu hU0
  have hflux_diff :
      deriv (fun y => (u t y) ^ p.m * deriv (v t) y) x -
          deriv (fun y => (U y) ^ p.m * deriv V y) x =
        fluxB1 p u v t x * (deriv (u t) x - deriv U x) +
          (fluxB2 p u v U t x +
              correctedChemZeroCoefficient p u v U t x) *
            (u t x - U x) +
          fluxB3 p U x * (deriv (v t) x - deriv V x) +
          fluxB4 p U x * (v t x - V x) := by
    rw [hflux_u, hflux_U]
    simpa only [correctedChemZeroCoefficient, add_sub_assoc] using hflux
  have hode := hTW.ode_U x
  have hdiff :
      ut t x =
        (iteratedDeriv 2 (u t) x - iteratedDeriv 2 U x) +
          c * (deriv (u t) x - deriv U x) -
          p.χ * (fluxB1 p u v t x *
              (deriv (u t) x - deriv U x) +
            (fluxB2 p u v U t x +
                correctedChemZeroCoefficient p u v U t x) *
              (u t x - U x) +
            fluxB3 p U x * (deriv (v t) x - deriv V x) +
            fluxB4 p U x * (v t x - V x)) +
          (1 - meanA (1 + p.α) u U t x) * (u t x - U x) := by
    rw [hPDE]
    linear_combination hode + hreact - p.χ * hflux_diff
  unfold weightedPopulationT weightedPopulationXX
    weightedPopulationX weightedPopulation
    weightedSignalX weightedSignal
    correctedJ2Coefficient
  rw [hdiff]
  ring
/-- The corrected pointwise weighted equation with all PDE and flux-expansion
inputs produced from a classical solution and explicit spatial regularity. -/
theorem weightedPerturbationEquation_corrected_of_classical
    (p : CMParams) {T η c t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu : 0 ≤ coMovingPath c u t x)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    weightedPopulationT η (coMovingMaterialTime c u) t x =
      weightedPopulationXX η (coMovingPath c u) U t x +
        (c - 2 * η) *
          weightedPopulationX η (coMovingPath c u) U t x +
        correctedJ2Coefficient p η c
            (coMovingPath c u) (coMovingPath c v) U t x *
          weightedPopulation η (coMovingPath c u) U t x -
        p.χ * fluxB1 p (coMovingPath c u) (coMovingPath c v) t x *
          weightedPopulationX η (coMovingPath c u) U t x -
        p.χ * fluxB3 p U x *
          weightedSignalX η (coMovingPath c v) V t x +
        p.χ * (η * fluxB3 p U x - fluxB4 p U x) *
          weightedSignal η (coMovingPath c v) V t x := by
  apply weightedPerturbationEquation_corrected p hTW hu
  · exact coMovingMaterialPDE_of_classical p hsol ht0 htT
  · exact coMovingFluxDerivative_realization_of_classical
      p hsol ht0 htT hu1 hv2
  · exact waveFluxDerivative_realization p hTW hU1 hV2
/-- Multiplying the corrected pointwise equation by `W` produces exactly the
diffusion, drift, and corrected remainder densities used below. -/
theorem correctedWeightedDensity_identity
    (p : CMParams) {η c t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U W Wx Wxx Z Zx WT : ℝ → ℝ}
    (heq : WT x =
      Wxx x + (c - 2 * η) * Wx x +
        correctedJ2Coefficient p η c u v U t x * W x -
        p.χ * fluxB1 p u v t x * Wx x -
        p.χ * fluxB3 p U x * Zx x +
        p.χ * (η * fluxB3 p U x - fluxB4 p U x) * Z x) :
    W x * WT x =
      W x * Wxx x + (c - 2 * η) * (Wx x * W x) +
        correctedRemainderDensity
          p η c u v U W Wx Z Zx t x := by
  rw [heq]
  unfold correctedRemainderDensity
  ring
/-- Classical-solution specialization of the multiplied density identity. -/
theorem correctedWeightedDensity_identity_of_classical
    (p : CMParams) {T η c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu : ∀ x, 0 ≤ coMovingPath c u t x)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    ∀ x,
      weightedPopulation η (coMovingPath c u) U t x *
          weightedPopulationT η
            (coMovingMaterialTime c u) t x =
        weightedPopulation η (coMovingPath c u) U t x *
            weightedPopulationXX η (coMovingPath c u) U t x +
          (c - 2 * η) *
            (weightedPopulationX η (coMovingPath c u) U t x *
              weightedPopulation η (coMovingPath c u) U t x) +
          correctedRemainderDensity p η c
            (coMovingPath c u) (coMovingPath c v) U
            (weightedPopulation η (coMovingPath c u) U t)
            (weightedPopulationX η (coMovingPath c u) U t)
            (weightedSignal η (coMovingPath c v) V t)
            (weightedSignalX η (coMovingPath c v) V t) t x := by
  intro x
  apply correctedWeightedDensity_identity p
  exact weightedPerturbationEquation_corrected_of_classical
    p hsol ht0 htT hTW (hu x) hu1 hv2 hU1 hV2
/-- Integrate the corrected weighted equation after multiplication by the
population perturbation.  Every integrability input is explicit, so no
Bochner integral can collapse to zero by convention. -/
theorem correctedWeightedTimeIntegral_eq
    (p : CMParams) {η c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U W Wx Wxx Z Zx WT : ℝ → ℝ}
    (hpoint : ∀ x,
      W x * WT x =
        W x * Wxx x + (c - 2 * η) * (Wx x * W x) +
          correctedRemainderDensity
            p η c u v U W Wx Z Zx t x)
    (hdiff : Integrable (fun x => W x * Wxx x))
    (hdrift : Integrable (fun x => Wx x * W x))
    (hrem : Integrable
      (correctedRemainderDensity p η c u v U W Wx Z Zx t)) :
    (∫ x, W x * WT x) =
      (∫ x, W x * Wxx x) +
        (c - 2 * η) * (∫ x, Wx x * W x) +
        ∫ x, correctedRemainderDensity
          p η c u v U W Wx Z Zx t x := by
  calc
    (∫ x, W x * WT x) =
        ∫ x, (W x * Wxx x + (c - 2 * η) * (Wx x * W x)) +
          correctedRemainderDensity
            p η c u v U W Wx Z Zx t x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = (∫ x, W x * Wxx x) +
          (c - 2 * η) * (∫ x, Wx x * W x) +
          ∫ x, correctedRemainderDensity
            p η c u v U W Wx Z Zx t x := by
      have hdrift' : Integrable
          (fun x => (c - 2 * η) * (Wx x * W x)) :=
        hdrift.const_mul (c - 2 * η)
      rw [← MeasureTheory.integral_const_mul,
        ← integral_add hdiff hdrift']
      simpa only [Pi.add_apply] using
        (integral_add (hdiff.add hdrift') hrem)
/-- The corrected scalar energy inequality after diffusion IBP, drift
cancellation, and resolver substitution.  This is the analytic shape of
(5.31), with the corrected coefficient. -/
theorem correctedHalfEnergy_deriv_le_of_remainder
    {c η C t : ℝ}
    {E W Wx Wxx WT : ℝ → ℝ} {IR : ℝ}
    (htime : deriv E t = ∫ x, W x * WT x)
    (hpde : (∫ x, W x * WT x) =
      (∫ x, W x * Wxx x) +
        (c - 2 * η) * (∫ x, Wx x * W x) + IR)
    (hdiff : (∫ x, W x * Wxx x) = -∫ x, (Wx x) ^ 2)
    (hdrift : (∫ x, Wx x * W x) = 0)
    (hrem : IR ≤
      (1 / 2 : ℝ) * (∫ x, (Wx x) ^ 2) +
        C * (∫ x, (W x) ^ 2))
    (hgrad_nonneg : 0 ≤ ∫ x, (Wx x) ^ 2) :
    deriv E t ≤ C * ∫ x, (W x) ^ 2 := by
  rw [htime, hpde, hdiff, hdrift]
  have hhalf :
      -(∫ x, (Wx x) ^ 2) +
          ((1 / 2 : ℝ) * (∫ x, (Wx x) ^ 2) +
            C * (∫ x, (W x) ^ 2)) ≤
        C * (∫ x, (W x) ^ 2) := by
    linarith
  linarith
/-- The constant moving-frame drift contributes zero on the whole line.  The
boundary condition is stated as decay of `W²`, which is exactly the boundary
term in integration by parts. -/
theorem wholeLine_weightedDriftIntegral_eq_zero
    (W Wx : ℝ → ℝ)
    (hW_deriv : ∀ x ∈ tsupport W, HasDerivAt W (Wx x) x)
    (hcross_int : Integrable (fun x : ℝ => Wx x * W x))
    (hdecay_bot : Tendsto (fun x : ℝ => W x * W x) atBot (𝓝 0))
    (hdecay_top : Tendsto (fun x : ℝ => W x * W x) atTop (𝓝 0)) :
    (∫ x : ℝ, Wx x * W x) = 0 := by
  have hcross_int' : Integrable (fun x : ℝ => W x * Wx x) := by
    simpa [mul_comm] using hcross_int
  have hIBP := Chemotaxis.Paper1.wholeLine_chemotaxis_postIBP_with_derivatives
    W Wx W Wx hW_deriv hW_deriv hcross_int' hcross_int
      hdecay_bot hdecay_top
  have hsame : (∫ x : ℝ, W x * Wx x) = ∫ x : ℝ, Wx x * W x := by
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  rw [hsame] at hIBP
  linarith
/-- Drift cancellation for the realized weighted population derivative. -/
theorem weightedPopulation_driftIntegral_eq_zero
    {η t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu1 : ContDiff ℝ 1 (u t)) (hU1 : ContDiff ℝ 1 U)
    (hcross : Integrable (fun x =>
      weightedPopulationX η u U t x *
        weightedPopulation η u U t x))
    (hdecay_bot : Tendsto (fun x =>
      weightedPopulation η u U t x *
        weightedPopulation η u U t x) atBot (𝓝 0))
    (hdecay_top : Tendsto (fun x =>
      weightedPopulation η u U t x *
        weightedPopulation η u U t x) atTop (𝓝 0)) :
    (∫ x, weightedPopulationX η u U t x *
        weightedPopulation η u U t x) = 0 := by
  apply wholeLine_weightedDriftIntegral_eq_zero
    (weightedPopulation η u U t)
    (weightedPopulationX η u U t)
  · intro x _
    exact weightedPopulation_space_hasDerivAt
      ((contDiff_one_iff_deriv.mp hu1).1 x)
      ((contDiff_one_iff_deriv.mp hU1).1 x)
  · exact hcross
  · exact hdecay_bot
  · exact hdecay_top
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- For a classical solution, the named lower-order source is exactly the
material derivative minus the diffusion and constant drift terms. -/
theorem weightedLowerOrderSource_eq_material_sub_principal_of_classical
    (p : CMParams) {T eta c t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu : 0 ≤ coMovingPath c u t x)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    weightedLowerOrderSource p eta c
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation eta (coMovingPath c u) U t)
        (weightedPopulationX eta (coMovingPath c u) U t)
        (weightedSignal eta (coMovingPath c v) V t)
        (weightedSignalX eta (coMovingPath c v) V t) t x =
      weightedPopulationT eta (coMovingMaterialTime c u) t x -
        weightedPopulationXX eta (coMovingPath c u) U t x -
        (c - 2 * eta) *
          weightedPopulationX eta (coMovingPath c u) U t x := by
  have heq := weightedPerturbationEquation_corrected_of_classical
    p (η := eta) hsol ht0 htT hTW hu hu1 hv2 hU1 hV2
  unfold weightedLowerOrderSource
  rw [heq]
  ring
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Topology
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A pointwise representative realizes the whole-line half energy as half
the squared norm of its `L²` class. -/
theorem wholeLineHalfEnergy_eq_halfNormSq_of_aeEq
    {phi : ℝ → ℝ → ℝ} {t : ℝ} (Z : WholeLineRealL2)
    (hrep : (Z : ℝ → ℝ) =ᵐ[volume] phi t) :
    Chemotaxis.Paper1.wholeLineHalfEnergy phi t =
      (1 / 2 : ℝ) * ‖Z‖ ^ 2 := by
  rw [Chemotaxis.Paper1.wholeLineHalfEnergy,
    MeasureTheory.integral_const_mul]
  rw [← real_inner_self_eq_norm_sq Z, MeasureTheory.L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hrep] with x hx
  simp [hx, pow_two]
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Real Set
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- A local power modulus on time differences gives a continuous
Banach-valued trajectory.  The unit-radius guard is exactly the one exported
by `exists_expWeightedL2_holder_of_weightGap`. -/
theorem continuous_of_local_rpow_holder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {theta C : ℝ} (htheta : 0 < theta)
    {Z : ℝ → E}
    (hholder : ∀ s t, |s - t| ≤ 1 →
      ‖Z s - Z t‖ ≤ C * |s - t| ^ theta) :
    Continuous Z := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hmajorTendsto : Tendsto
      (fun s : ℝ => C * |s - t| ^ theta) (nhds t) (nhds 0) := by
    have hcont : Continuous (fun s : ℝ => C * |s - t| ^ theta) :=
      continuous_const.mul
        ((continuous_id.sub continuous_const).abs.rpow_const
          (fun _ => Or.inr htheta.le))
    have ht : Tendsto (fun s : ℝ => C * |s - t| ^ theta)
        (nhds t) (nhds (C * |t - t| ^ theta)) := hcont.continuousAt
    simpa only [sub_self, abs_zero, Real.zero_rpow (ne_of_gt htheta),
      mul_zero] using ht
  have hbound : ∀ᶠ s in nhds t,
      ‖Z s - Z t‖ ≤ C * |s - t| ^ theta := by
    filter_upwards [Metric.ball_mem_nhds t zero_lt_one] with s hs
    apply hholder s t
    have hs' : dist s t < 1 := by
      simpa only [Metric.mem_ball, dist_comm] using hs
    simpa only [Real.dist_eq] using hs'.le
  exact squeeze_zero'
    (Eventually.of_forall fun s => norm_nonneg (Z s - Z t))
    hbound hmajorTendsto
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineRealL2Section_coe_ae
    {ι : Type*} (g : ι → ℝ → ℝ)
    (hg_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume)
    (s : ι) :
    (((wholeLineRealL2Section g hg_meas hg2 s : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] g s) := by
  exact wholeLineRealL2OfSqIntegrable_coe_ae
    (g s) (hg_meas s) (hg2 s)
/-- The squared distance between two canonical `L²` sections is the concrete
square integral of the difference of their representatives. -/
theorem wholeLineRealL2Section_norm_sub_sq
    {ι : Type*} (g : ι → ℝ → ℝ)
    (hg_meas : ∀ s, AEStronglyMeasurable (g s) volume)
    (hg2 : ∀ s, Integrable (fun x : ℝ => g s x ^ 2) volume)
    (s t : ι) :
    ‖wholeLineRealL2Section g hg_meas hg2 s -
        wholeLineRealL2Section g hg_meas hg2 t‖ ^ 2 =
      ∫ x : ℝ, (g s x - g t x) ^ 2 := by
  let Zs := wholeLineRealL2Section g hg_meas hg2 s
  let Zt := wholeLineRealL2Section g hg_meas hg2 t
  have hrep :
      (((Zs - Zt : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        fun x => g s x - g t x) := by
    filter_upwards [
      Lp.coeFn_sub Zs Zt,
      wholeLineRealL2Section_coe_ae g hg_meas hg2 s,
      wholeLineRealL2Section_coe_ae g hg_meas hg2 t]
      with x hsub hs ht
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hs, ht]
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq
    (Zs - Zt) (Zs - Zt) hrep hrep
  rw [real_inner_self_eq_norm_sq] at hinner
  simpa only [Zs, Zt, pow_two] using hinner.symm
/-- A Bochner integral in the whole-line `L²` space agrees almost everywhere
with the pointwise scalar integral of any representative, provided only local
product integrability on finite-measure spatial windows.  No global spatial
`L¹` hypothesis is imposed. -/
theorem wholeLineRealL2_integral_coe_ae_of_local_prod_integrable
    {ι : Type*} [MeasurableSpace ι]
    {μ : Measure ι} [SigmaFinite μ]
    {Z : ι → WholeLineRealL2} {g : ι → ℝ → ℝ}
    (hZint : Integrable Z μ)
    (hrep : ∀ᵐ s ∂μ,
      (((Z s : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] g s))
    (hlocal : ∀ A : Set ℝ, MeasurableSet A →
      (volume : Measure ℝ) A < ⊤ →
      Integrable
        (fun z : ι × ℝ => A.indicator (g z.1) z.2)
        (μ.prod volume)) :
    ((((∫ s, Z s ∂μ) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x => ∫ s, g s x ∂μ) := by
  let H : WholeLineRealL2 := ∫ s, Z s ∂μ
  let h : ℝ → ℝ := fun x => ∫ s, g s x ∂μ
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro A hA hAfin
    exact integrableOn_Lp_of_measure_ne_top H
      fact_one_le_two_ennreal.elim hAfin.ne
  · intro A hA hAfin
    have hprod := hlocal A hA hAfin
    have hxint : Integrable
        (fun x => ∫ s, A.indicator (g s) x ∂μ) volume :=
      hprod.integral_prod_right
    apply (integrable_indicator_iff hA).mp
    refine hxint.congr ?_
    filter_upwards with x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, integral_zero]
  · intro A hA hAfin
    let I : WholeLineRealL2 :=
      indicatorConstLp 2 hA hAfin.ne (1 : ℝ)
    have hinner_integral :
        (⟪I, H⟫ : ℝ) = ∫ s, (⟪I, Z s⟫ : ℝ) ∂μ := by
      dsimp only [H]
      exact ((innerSL ℝ I).integral_comp_comm hZint).symm
    have hinner_rep : ∀ᵐ s ∂μ,
        (⟪I, Z s⟫ : ℝ) = ∫ x in A, g s x := by
      filter_upwards [hrep] with s hs
      have hI := L2.inner_indicatorConstLp_one hA hAfin.ne (Z s)
      rw [show I = indicatorConstLp 2 hA hAfin.ne (1 : ℝ) by rfl]
      refine hI.trans (setIntegral_congr_ae hA ?_)
      filter_upwards [hs] with x hx
      exact fun _ => hx
    have hswap := integral_integral_swap
      (μ := μ) (ν := volume)
      (f := fun s x => A.indicator (g s) x)
      (hlocal A hA hAfin)
    have hswap' :
        (∫ s, ∫ x in A, g s x ∂volume ∂μ) =
          ∫ x in A, ∫ s, g s x ∂μ ∂volume := by
      calc
        (∫ s, ∫ x in A, g s x ∂volume ∂μ) =
            ∫ s, ∫ x, A.indicator (g s) x ∂volume ∂μ := by
          simp only [integral_indicator hA]
        _ = ∫ x, ∫ s, A.indicator (g s) x ∂μ ∂volume := hswap
        _ = ∫ x, A.indicator (fun x => ∫ s, g s x ∂μ) x ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          by_cases hx : x ∈ A
          · simp only [Set.indicator_of_mem hx]
          · simp only [Set.indicator_of_notMem hx, integral_zero]
        _ = ∫ x in A, ∫ s, g s x ∂μ ∂volume := by
          rw [integral_indicator hA]
    calc
      (∫ x in A, (H : ℝ → ℝ) x) = (⟪I, H⟫ : ℝ) :=
        (L2.inner_indicatorConstLp_one hA hAfin.ne H).symm
      _ = ∫ s, (⟪I, Z s⟫ : ℝ) ∂μ := hinner_integral
      _ = ∫ s, ∫ x in A, g s x ∂volume ∂μ :=
        integral_congr_ae hinner_rep
      _ = ∫ x in A, ∫ s, g s x ∂μ ∂volume := hswap'
      _ = ∫ x in A, h x ∂volume := by rfl
/-- Interval-integral specialization of the local Bochner/Fubini bridge. -/
theorem wholeLineRealL2_intervalIntegral_coe_ae_of_local_prod_integrable
    {a b : ℝ} (hab : a ≤ b)
    {Z : ℝ → WholeLineRealL2} {g : ℝ → ℝ → ℝ}
    (hZint : IntervalIntegrable Z volume a b)
    (hrep : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      (((Z s : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] g s))
    (hlocal : ∀ A : Set ℝ, MeasurableSet A →
      (volume : Measure ℝ) A < ⊤ →
      Integrable
        (fun z : ℝ × ℝ => A.indicator (g z.1) z.2)
        ((volume.restrict (Set.Ioc a b)).prod volume)) :
    ((((∫ s in a..b, Z s) : WholeLineRealL2) : ℝ → ℝ)
      =ᵐ[volume] fun x => ∫ s in a..b, g s x) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  change
    ((((∫ s, Z s ∂(volume.restrict (Set.Ioc a b))) : WholeLineRealL2) :
        ℝ → ℝ) =ᵐ[volume]
      fun x => ∫ s, g s x ∂(volume.restrict (Set.Ioc a b)))
  exact wholeLineRealL2_integral_coe_ae_of_local_prod_integrable
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hZint)
    hrep hlocal
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Three-term square estimate used to recover the classical Hessian from
the full constant-coefficient generator. -/
theorem sub_sub_sq_le_three_sum_sq (a b c : ℝ) :
    (a - b - c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - (-b)), sq_nonneg (a - (-c)),
    sq_nonneg ((-b) - (-c))]
/-- If the full moving/conjugated generator is in `L2`, and the value and
first derivative are in `L2`, then the genuine classical second derivative
is in `L2`.  The decomposition is explicit so this result is independent of
how the generator bound was obtained. -/
theorem secondDerivative_sq_integrable_of_generator_decomposition
    {d lambda : ℝ} {G W Wx Wxx : ℝ → ℝ}
    (hWxx_meas : AEStronglyMeasurable Wxx volume)
    (hdecomp : ∀ x, G x = Wxx x + d * Wx x + lambda * W x)
    (hG2 : Integrable (fun x : ℝ => G x ^ 2) volume)
    (hW2 : Integrable (fun x : ℝ => W x ^ 2) volume)
    (hWx2 : Integrable (fun x : ℝ => Wx x ^ 2) volume) :
    Integrable (fun x : ℝ => Wxx x ^ 2) volume := by
  let major : ℝ → ℝ := fun x =>
    3 * (G x ^ 2 + (d * Wx x) ^ 2 + (lambda * W x) ^ 2)
  have hdWx : Integrable (fun x : ℝ => (d * Wx x) ^ 2) volume := by
    simpa only [mul_pow] using hWx2.const_mul (d ^ 2)
  have hlW : Integrable (fun x : ℝ => (lambda * W x) ^ 2) volume := by
    simpa only [mul_pow] using hW2.const_mul (lambda ^ 2)
  have hmajor : Integrable major volume := by
    exact ((hG2.add hdWx).add hlW).const_mul 3
  refine hmajor.mono' (hWxx_meas.pow 2) ?_
  filter_upwards with x
  have hpoint := sub_sub_sq_le_three_sum_sq
    (G x) (d * Wx x) (lambda * W x)
  have hWxx : Wxx x = G x - d * Wx x - lambda * W x := by
    rw [hdecomp x]
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hWxx]
  simpa only [major] using hpoint
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- The full corrected energy is the squared weighted population norm. -/
theorem weightedEnergy_eq_weightedPopulationIntegral
    (η c : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t : ℝ) :
    weightedEnergy η c u U t =
      ∫ x, (weightedPopulation η (coMovingPath c u) U t x) ^ 2 := by
  unfold weightedEnergy weightedHalfEnergy
    Chemotaxis.Paper1.wholeLineHalfEnergy
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring
/-- Doubling the half-energy derivative gives the derivative of the full
energy used in the theorem statement. -/
theorem weightedEnergy_hasDerivAt_of_half
    {η c t d : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hhalf : HasDerivAt (weightedHalfEnergy η c u U) d t) :
    HasDerivAt (weightedEnergy η c u U) (2 * d) t := by
  have hsimpa := hhalf.const_mul 2
  exact hsimpa
/-- Scalar conversion from the corrected half-energy inequality to the
full-energy differential inequality consumed by the Section 5 Gronwall
argument. -/
theorem weightedEnergy_deriv_le_of_half
    {η c t d q : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hhalf : HasDerivAt (weightedHalfEnergy η c u U) d t)
    (hle : d ≤ q * ∫ x,
      (weightedPopulation η (coMovingPath c u) U t x) ^ 2) :
    deriv (weightedEnergy η c u U) t ≤
      2 * q * weightedEnergy η c u U t := by
  have hfull := weightedEnergy_hasDerivAt_of_half hhalf
  rw [hfull.deriv,
    weightedEnergy_eq_weightedPopulationIntegral]
  nlinarith
/-- Two square-integrable continuous real fields have an integrable product.
This is the whole-line Young inequality in the exact form needed for the
energy boundary terms. -/
theorem integrable_mul_of_sq_integrable_of_continuous
    {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf2 : Integrable (fun x => (f x) ^ 2))
    (hg2 : Integrable (fun x => (g x) ^ 2)) :
    Integrable (fun x => f x * g x) := by
  let dom : ℝ → ℝ := fun x =>
    (1 / 2 : ℝ) * (f x) ^ 2 + (1 / 2 : ℝ) * (g x) ^ 2
  have hdom : Integrable dom := by
    dsimp [dom]
    exact (hf2.const_mul (1 / 2 : ℝ)).add
      (hg2.const_mul (1 / 2 : ℝ))
  refine Integrable.mono' hdom (hf.mul hg).aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs]
  have hyoung := two_mul_le_add_sq |f x| |g x|
  rw [sq_abs, sq_abs] at hyoung
  dsimp [dom]
  rw [abs_mul]
  nlinarith
/-- The whole-line boundary decay used by diffusion integration by parts and
drift cancellation follows from the weighted `H²` integrability already
needed by the energy identity.  Thus these four tail limits and the drift
product integrability are not independent Cauchy hypotheses. -/
theorem weightedPopulation_spatial_product_data
    {η t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (u t)) (hU2 : ContDiff ℝ 2 U)
    (hW2 : Integrable (fun x =>
      (weightedPopulation η u U t x) ^ 2))
    (hWx2 : Integrable (fun x =>
      (weightedPopulationX η u U t x) ^ 2))
    (hWWxx : Integrable (fun x =>
      weightedPopulation η u U t x *
        weightedPopulationXX η u U t x)) :
    Integrable (fun x =>
        weightedPopulationX η u U t x *
          weightedPopulation η u U t x) ∧
      Tendsto (fun x =>
        weightedPopulation η u U t x *
          weightedPopulationX η u U t x) atBot (𝓝 0) ∧
      Tendsto (fun x =>
        weightedPopulation η u U t x *
          weightedPopulationX η u U t x) atTop (𝓝 0) ∧
      Tendsto (fun x =>
        weightedPopulation η u U t x *
          weightedPopulation η u U t x) atBot (𝓝 0) ∧
      Tendsto (fun x =>
        weightedPopulation η u U t x *
          weightedPopulation η u U t x) atTop (𝓝 0) := by
  have hu1 : ContDiff ℝ 1 (u t) := hu2.of_le (by norm_num)
  have hU1 : ContDiff ℝ 1 U := hU2.of_le (by norm_num)
  have hWder : ∀ x,
      HasDerivAt (weightedPopulation η u U t)
        (weightedPopulationX η u U t x) x := by
    intro x
    exact weightedPopulation_space_hasDerivAt
      ((contDiff_one_iff_deriv.mp hu1).1 x)
      ((contDiff_one_iff_deriv.mp hU1).1 x)
  have hWxder : ∀ x,
      HasDerivAt (weightedPopulationX η u U t)
        (weightedPopulationXX η u U t x) x := by
    intro x
    exact weightedPopulationX_space_hasDerivAt hu2 hU2
  have hWcont : Continuous (weightedPopulation η u U t) :=
    continuous_iff_continuousAt.mpr fun x => (hWder x).continuousAt
  have hWxcont : Continuous (weightedPopulationX η u U t) :=
    continuous_iff_continuousAt.mpr fun x => (hWxder x).continuousAt
  have hWWx : Integrable (fun x =>
      weightedPopulation η u U t x *
        weightedPopulationX η u U t x) :=
    integrable_mul_of_sq_integrable_of_continuous
      hWcont hWxcont hW2 hWx2
  have hWxW : Integrable (fun x =>
      weightedPopulationX η u U t x *
        weightedPopulation η u U t x) := by
    simpa only [mul_comm] using hWWx
  have hWxWx : Integrable (fun x =>
      weightedPopulationX η u U t x *
        weightedPopulationX η u U t x) := by
    simpa only [pow_two] using hWx2
  have hdiffDerivInt : Integrable (fun x =>
      weightedPopulationX η u U t x *
          weightedPopulationX η u U t x +
        weightedPopulation η u U t x *
          weightedPopulationXX η u U t x) :=
    hWxWx.add hWWxx
  have hdiffDeriv : ∀ x, HasDerivAt
      (fun y => weightedPopulation η u U t y *
        weightedPopulationX η u U t y)
      (weightedPopulationX η u U t x *
          weightedPopulationX η u U t x +
        weightedPopulation η u U t x *
          weightedPopulationXX η u U t x) x := by
    intro x
    exact (hWder x).mul (hWxder x)
  have hdiffBot := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic
    (a := 0) (fun x _hx => hdiffDeriv x)
    hdiffDerivInt.integrableOn hWWx.integrableOn
  have hdiffTop := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (a := 0) (fun x _hx => hdiffDeriv x)
    hdiffDerivInt.integrableOn hWWx.integrableOn
  have hdriftInt : Integrable (fun x =>
      weightedPopulation η u U t x *
        weightedPopulation η u U t x) := by
    simpa only [pow_two] using hW2
  have hdriftDerivInt : Integrable (fun x =>
      weightedPopulationX η u U t x *
          weightedPopulation η u U t x +
        weightedPopulation η u U t x *
          weightedPopulationX η u U t x) :=
    hWxW.add hWWx
  have hdriftDeriv : ∀ x, HasDerivAt
      (fun y => weightedPopulation η u U t y *
        weightedPopulation η u U t y)
      (weightedPopulationX η u U t x *
          weightedPopulation η u U t x +
        weightedPopulation η u U t x *
          weightedPopulationX η u U t x) x := by
    intro x
    exact (hWder x).mul (hWder x)
  have hdriftBot := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic
    (a := 0) (fun x _hx => hdriftDeriv x)
    hdriftDerivInt.integrableOn hdriftInt.integrableOn
  have hdriftTop := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (a := 0) (fun x _hx => hdriftDeriv x)
    hdriftDerivInt.integrableOn hdriftInt.integrableOn
  exact ⟨hWxW, hdiffBot, hdiffTop, hdriftBot, hdriftTop⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Exact exponential conjugation of the corrected flux-derivative identity.
The two derivative realizations are supplied by the classical PDE and the
traveling-wave elliptic equation. -/
theorem weightedFluxDerivativeExpanded_eq
    (p : CMParams) {T eta c t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu : 0 ≤ coMovingPath c u t x) (hU : 0 ≤ U x)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    Real.exp (eta * x) *
        (deriv
            (fun y => (coMovingPath c u t y) ^ p.m *
              deriv (coMovingPath c v t) y) x -
          deriv (fun y => (U y) ^ p.m * deriv V y) x) =
      weightedFluxDerivativeExpanded p eta
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation eta (coMovingPath c u) U t)
        (weightedPopulationX eta (coMovingPath c u) U t)
        (weightedSignal eta (coMovingPath c v) V t)
        (weightedSignalX eta (coMovingPath c v) V t) t x := by
  rw [coMovingFluxDerivative_realization_of_classical
      p hsol ht0 htT hu1 hv2,
    waveFluxDerivative_realization p hTW hU1 hV2,
    chemFluxDifference_expansion_corrected p
      (coMovingPath c u) (coMovingPath c v) U V t x hu hU]
  unfold weightedFluxDerivativeExpanded
  unfold weightedPopulationX weightedPopulation
  unfold weightedSignalX weightedSignal
  unfold correctedChemZeroCoefficient
  ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- Pointwise form of the positive-window `1/2`-Holder estimate. -/
theorem exists_wholeLineCauchyBUCMildFixedPoint_time_pointwise_sqrt_holder_positive_window
    (p : CMParams) {M T a b theta eta : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hrel : eta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
        |t - s| ≤ 1 →
        |(wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) t).1 x -
            (wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1 x| ≤
          H * |t - s| ^ (1 / 2 : ℝ) := by
  rcases
      exists_wholeLineCauchyBUCMildFixedPoint_time_sqrt_holder_positive_window
        p hM hT ha hab hbT u₀ hsmall htheta0 htheta1
          heta0 heta1 hrel hstrip with
    ⟨H, hH, htime⟩
  refine ⟨H, hH, ?_⟩
  intro s hs t ht x hst
  exact
    (WholeLineBUC.pointwise_abs_sub_le_dist
      (wholeLineBUCTrajectoryExtend hT
        (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) t)
      (wholeLineBUCTrajectoryExtend hT
        (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s) x).trans
      (htime s hs t ht hst)
/-- Co-moving evaluation preserves a positive power time modulus for the
differentiated physical flux.  The extra spatial displacement is controlled
by the common spatial Holder modulus already available on the window. -/
theorem wholeLineCauchyFluxSourceTrajectory_deriv_coMoving_time_holder_positive_window
    (p : CMParams) {M T a b theta eta : ℝ} (c : ℝ)
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hrel : eta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M) :
    ∃ q C : ℝ, 0 < q ∧ q ≤ 1 ∧ 0 ≤ C ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
        |t - s| ≤ 1 →
        |deriv
              (wholeLineCauchyFluxSourceTrajectory p hM hT
                (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) t).1
              (x + c * t) -
            deriv
              (wholeLineCauchyFluxSourceTrajectory p hM hT
                (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
              (x + c * s)| ≤
          C * |t - s| ^ q := by
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let F : ℝ → WholeLineBUC :=
    wholeLineCauchyFluxSourceTrajectory p hM hT U
  have hstripWindow : ∀ z ∈ Set.Icc a b, ∀ x,
      (wholeLineBUCTrajectoryExtend hT U z).1 x ∈ Set.Icc (0 : ℝ) M := by
    intro z hz x
    have hz0 : 0 ≤ z := ha.le.trans hz.1
    have hzT : z ≤ T := hz.2.trans hbT
    let zz : Set.Icc (0 : ℝ) T := ⟨z, hz0, hzT⟩
    have hext : wholeLineBUCTrajectoryExtend hT U z = U zz :=
      wholeLineBUCTrajectoryExtend_eq hT U zz.2
    rw [hext]
    exact hstrip zz x
  rcases wholeLineCauchyFluxSourceTrajectory_deriv_time_holder_positive_window
      p hM hT ha hab hbT u₀ hsmall htheta0 htheta1
        heta0 heta1 hrel hstrip with
    ⟨alpha, Ct, halpha0, halpha1, hCt, htime⟩
  rcases wholeLineCauchyFluxSourceTrajectory_deriv_holder_positive_window
      p hM hT ha hab hbT u₀ hsmall htheta0 htheta1
        heta0 heta1 hrel hstripWindow with
    ⟨rho, K, hrho0, hrho1, hK, hspace⟩
  let q : ℝ := min alpha rho
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hqalpha : q ≤ alpha := min_le_left _ _
  have hqrho : q ≤ rho := min_le_right _ _
  have hq1 : q ≤ 1 := hqalpha.trans halpha1
  let C : ℝ := Ct + K * |c| ^ rho
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨q, C, hq0, hq1, hC, ?_⟩
  intro s hs t ht x hdist
  by_cases hts : t = s
  · subst t
    simp [Real.zero_rpow hq0.ne']
  let d : ℝ := |t - s|
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hdpos : 0 < d := by
    dsimp [d]
    exact abs_pos.mpr (sub_ne_zero.mpr hts)
  have hd1 : d ≤ 1 := by simpa [d] using hdist
  have hdalpha : d ^ alpha ≤ d ^ q :=
    Real.rpow_le_rpow_of_exponent_ge' hd0 hd1 hq0.le hqalpha
  have hdrho : d ^ rho ≤ d ^ q :=
    Real.rpow_le_rpow_of_exponent_ge' hd0 hd1 hq0.le hqrho
  have hshift : |(x + c * t) - (x + c * s)| = |c| * d := by
    rw [show (x + c * t) - (x + c * s) = c * (t - s) by ring,
      abs_mul]
  have hspatial :
      |deriv (F s).1 (x + c * t) - deriv (F s).1 (x + c * s)| ≤
        K * |c| ^ rho * d ^ q := by
    calc
      |deriv (F s).1 (x + c * t) - deriv (F s).1 (x + c * s)| ≤
          K * |(x + c * t) - (x + c * s)| ^ rho := by
            simpa [F, U] using hspace s hs (x + c * t) (x + c * s)
      _ = K * (|c| ^ rho * d ^ rho) := by
        rw [hshift, Real.mul_rpow (abs_nonneg c) hd0]
      _ ≤ K * (|c| ^ rho * d ^ q) := by gcongr
      _ = K * |c| ^ rho * d ^ q := by ring
  have htemporal :
      |deriv (F t).1 (x + c * t) - deriv (F s).1 (x + c * t)| ≤
        Ct * d ^ q := by
    calc
      |deriv (F t).1 (x + c * t) - deriv (F s).1 (x + c * t)| ≤
          Ct * |t - s| ^ alpha := by
            simpa [F, U] using htime s hs t ht (x + c * t) hdist
      _ = Ct * d ^ alpha := by rfl
      _ ≤ Ct * d ^ q := mul_le_mul_of_nonneg_left hdalpha hCt
  calc
    |deriv
          (wholeLineCauchyFluxSourceTrajectory p hM hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) t).1
          (x + c * t) -
        deriv
          (wholeLineCauchyFluxSourceTrajectory p hM hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
          (x + c * s)| =
        |deriv (F t).1 (x + c * t) - deriv (F s).1 (x + c * s)| := by rfl
    _ ≤ |deriv (F t).1 (x + c * t) - deriv (F s).1 (x + c * t)| +
          |deriv (F s).1 (x + c * t) - deriv (F s).1 (x + c * s)| := by
            rw [show
              deriv (F t).1 (x + c * t) - deriv (F s).1 (x + c * s) =
                (deriv (F t).1 (x + c * t) - deriv (F s).1 (x + c * t)) +
                (deriv (F s).1 (x + c * t) - deriv (F s).1 (x + c * s)) by
                  ring]
            exact abs_add_le _ _
    _ ≤ Ct * d ^ q + K * |c| ^ rho * d ^ q :=
      add_le_add htemporal hspatial
    _ = C * |t - s| ^ q := by
      dsimp [C, d]
      ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- The four-term lower-order source, after removal of the zero-order growth
already contained in `weightedMovingHeatEta`, is exactly the physical
chemotaxis-plus-reaction forcing. -/
theorem weightedLowerOrderSource_sub_growth_eq_generatorForcing
    (p : CMParams) {T eta c t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu : 0 ≤ coMovingPath c u t x) (hU : 0 ≤ U x)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    weightedLowerOrderSource p eta c
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation eta (coMovingPath c u) U t)
        (weightedPopulationX eta (coMovingPath c u) U t)
        (weightedSignal eta (coMovingPath c v) V t)
        (weightedSignalX eta (coMovingPath c v) V t) t x -
      (eta ^ 2 - c * eta) *
          weightedPopulation eta (coMovingPath c u) U t x =
        weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V t x := by
  have hflux := weightedFluxDerivativeExpanded_eq
    p (eta := eta) (t := t) (x := x)
    hsol ht0 htT hTW hu hU hu1 hv2 hU1 hV2
  have hpow_u : coMovingPath c u t x *
      (coMovingPath c u t x) ^ p.α =
      (coMovingPath c u t x) ^ (1 + p.α) := by
    rw [Real.rpow_add_of_nonneg hu zero_le_one
      (zero_le_one.trans p.hα), Real.rpow_one]
  have hpow_U : U x * (U x) ^ p.α = (U x) ^ (1 + p.α) := by
    rw [Real.rpow_add_of_nonneg hU zero_le_one
      (zero_le_one.trans p.hα), Real.rpow_one]
  have hreact :
      reactionFun p.α (coMovingPath c u t x) -
          reactionFun p.α (U x) =
        (1 - meanA (1 + p.α) (coMovingPath c u) U t x) *
          (coMovingPath c u t x - U x) := by
    have hA := meanA_mul_sub
      (1 + p.α) (coMovingPath c u) U t x
    unfold reactionFun
    rw [show coMovingPath c u t x *
          (1 - coMovingPath c u t x ^ p.α) =
        coMovingPath c u t x -
          coMovingPath c u t x * coMovingPath c u t x ^ p.α by ring,
      show U x * (1 - U x ^ p.α) =
        U x - U x * U x ^ p.α by ring,
      hpow_u, hpow_U]
    ring_nf at hA ⊢
    linarith
  unfold weightedLowerOrderSource correctedJ2Coefficient
    weightedGeneratorForcing weightedPopulation
  rw [show Real.exp (eta * x) *
        (-p.χ *
            (deriv
                (fun y => coMovingPath c u t y ^ p.m *
                  deriv (coMovingPath c v t) y) x -
              deriv (fun y => U y ^ p.m * deriv V y) x) +
          (reactionFun p.α (coMovingPath c u t x) -
            reactionFun p.α (U x))) =
      -p.χ * (Real.exp (eta * x) *
        (deriv
            (fun y => coMovingPath c u t y ^ p.m *
              deriv (coMovingPath c v t) y) x -
          deriv (fun y => U y ^ p.m * deriv V y) x)) +
        Real.exp (eta * x) *
          (reactionFun p.α (coMovingPath c u t x) -
            reactionFun p.α (U x)) by ring,
      hflux]
  unfold weightedFluxDerivativeExpanded
    weightedPopulationX weightedPopulation
    weightedSignalX weightedSignal
  rw [hreact]
  ring
/-- Moving the observation point at constant speed preserves the canonical
positive-window square-root time modulus. -/
theorem exists_wholeLineCauchyBUCMildFixedPoint_coMoving_time_sqrt_holder_positive_window
    (p : CMParams) {M T a b theta zeta : ℝ} (c : ℝ)
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
    (hrel : zeta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
        |t - s| ≤ 1 →
        |(wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) t).1
              (x + c * t) -
            (wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
              (x + c * s)| ≤
          H * |t - s| ^ (1 / 2 : ℝ) := by
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  rcases
      exists_wholeLineCauchyBUCMildFixedPoint_time_pointwise_sqrt_holder_positive_window
        p hM hT ha hab hbT u₀ hsmall htheta0 htheta1
          hzeta0 hzeta1 hrel hstrip with
    ⟨Ht, hHt, htime⟩
  have hstripWindow : ∀ s ∈ Set.Icc a b, ∀ x,
      (wholeLineBUCTrajectoryExtend hT U s).1 x ∈ Set.Icc (0 : ℝ) M := by
    intro s hs x
    let zs : Set.Icc (0 : ℝ) T :=
      ⟨s, (ha.trans_le hs.1).le, hs.2.trans hbT⟩
    have hext : wholeLineBUCTrajectoryExtend hT U s = U zs :=
      wholeLineBUCTrajectoryExtend_eq hT U zs.2
    rw [hext]
    exact hstrip zs x
  rcases wholeLineCauchyBUCMildFixedPoint_spatial_deriv_bounded_positive_window
      p hM hT ha hab hbT u₀ hsmall htheta0 htheta1
        hzeta0 hzeta1 hrel hstripWindow with
    ⟨Bx, hBx, hderiv⟩
  let H : ℝ := Ht + Bx * |c|
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨H, hH, ?_⟩
  intro s hs t ht x hdist
  let d : ℝ := |t - s|
  have hd0 : 0 ≤ d := abs_nonneg _
  have hd1 : d ≤ 1 := by simpa only [d] using hdist
  have hdsqrt : d ≤ d ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hs0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
    have hs1 : Real.sqrt d ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hd1
    nlinarith [Real.sq_sqrt hd0]
  have htemporal :
      |(wholeLineBUCTrajectoryExtend hT U t).1 (x + c * t) -
          (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * t)| ≤
        Ht * d ^ (1 / 2 : ℝ) := by
    simpa only [U, d] using htime s hs t ht (x + c * t) hdist
  have hsdiff : Differentiable ℝ
      (wholeLineBUCTrajectoryExtend hT U s).1 := by
    intro y
    let zs : Set.Icc (0 : ℝ) T :=
      ⟨s, (ha.trans_le hs.1).le, hs.2.trans hbT⟩
    have hext : wholeLineBUCTrajectoryExtend hT U s = U zs :=
      wholeLineBUCTrajectoryExtend_eq hT U zs.2
    have hy :=
      (wholeLineCauchyBUCMildFixedPoint_spatial_hasDerivAt_positive
        p hM hT u₀ hsmall zs (ha.trans_le hs.1) y).differentiableAt
    simpa [U, hext] using hy
  have hspatial :
      |(wholeLineBUCTrajectoryExtend hT U s).1 (x + c * t) -
          (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)| ≤
        Bx * |c| * d := by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (s := Set.univ)
      (f := (wholeLineBUCTrajectoryExtend hT U s).1)
      (C := Bx)
      (fun y _ => hsdiff y)
      (fun y _ => by
        rw [Real.norm_eq_abs]
        exact hderiv s hs y)
      convex_univ (Set.mem_univ (x + c * t))
      (Set.mem_univ (x + c * s))
    calc
      |(wholeLineBUCTrajectoryExtend hT U s).1 (x + c * t) -
          (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)| ≤
          Bx * |(x + c * t) - (x + c * s)| := by
            simpa [Real.norm_eq_abs, abs_sub_comm] using hmv
      _ = Bx * |c| * d := by
        rw [show (x + c * t) - (x + c * s) = c * (t - s) by ring,
          abs_mul]
        dsimp only [d]
        ring
  calc
    |(wholeLineBUCTrajectoryExtend hT U t).1 (x + c * t) -
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)| ≤
      |(wholeLineBUCTrajectoryExtend hT U t).1 (x + c * t) -
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * t)| +
      |(wholeLineBUCTrajectoryExtend hT U s).1 (x + c * t) -
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)| := by
          exact abs_sub_le _ _ _
    _ ≤ Ht * d ^ (1 / 2 : ℝ) + Bx * |c| * d :=
      add_le_add htemporal hspatial
    _ ≤ Ht * d ^ (1 / 2 : ℝ) +
        Bx * |c| * d ^ (1 / 2 : ℝ) := by gcongr
    _ = H * |t - s| ^ (1 / 2 : ℝ) := by
      dsimp [H, d]
      ring
/-- On a physical strip the canonical truncated-flux representative is the
genuine co-moving generator forcing. -/
theorem canonicalGeneratorForcingRaw_exp_eq_weighted
    (p : CMParams) {M T eta c s : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (U : WholeLineBUCTrajectory T) (Uw Vw : ℝ → ℝ)
    (hstrip : ∀ y,
      (wholeLineBUCTrajectoryExtend hT U s).1 y ∈ Set.Icc (0 : ℝ) M)
    (x : ℝ) :
    let u : ℝ → ℝ → ℝ := fun t y =>
      (wholeLineBUCTrajectoryExtend hT U t).1 y
    let v : ℝ → ℝ → ℝ := fun t => frozenElliptic p (u t)
    Real.exp (eta * x) *
        canonicalGeneratorForcingRaw p c hM hT U Uw Vw s x =
      weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) Uw Vw s x := by
  dsimp only
  let u : ℝ → ℝ → ℝ := fun t y =>
    (wholeLineBUCTrajectoryExtend hT U t).1 y
  let v : ℝ → ℝ → ℝ := fun t => frozenElliptic p (u t)
  have hfluxEq :
      (wholeLineCauchyFluxSourceTrajectory p hM hT U s).1 =
        wholeLineChemotaxisFlux p (u s) := by
    funext y
    simpa [u, wholeLineCauchyFluxSourceTrajectory] using congrFun
      (wholeLineCauchyTruncatedFlux_eq_of_mem_Icc p hM hstrip) y
  have hcoFlux :
      (fun y => (coMovingPath c u s y) ^ p.m *
          deriv (coMovingPath c v s) y) =
        (fun y => wholeLineChemotaxisFlux p (u s) (y + c * s)) := by
    funext y
    unfold wholeLineChemotaxisFlux coMovingPath
    dsimp only [v]
    rw [deriv_comp_add_const]
  have hdynamic :
      deriv
          (fun y => (coMovingPath c u s y) ^ p.m *
            deriv (coMovingPath c v s) y) x =
        deriv
          (wholeLineCauchyFluxSourceTrajectory p hM hT U s).1
          (x + c * s) := by
    rw [hcoFlux, deriv_comp_add_const, hfluxEq]
  unfold canonicalGeneratorForcingRaw
    weightedGeneratorForcing
  rw [hdynamic]
  rfl
/-- The complete canonical physical forcing has a positive power time
modulus on every compact positive-time window.  Both nonlinear pieces are
produced internally: the chemotaxis term uses the differentiated co-moving
flux modulus, and the reaction term uses the co-moving population modulus
and the committed reaction Lipschitz estimate. -/
theorem exists_canonicalGeneratorForcingRaw_time_holder_positive_window
    (p : CMParams) {M T a b theta zeta : ℝ} (c : ℝ)
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
    (hrel : zeta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    (Uw Vw : ℝ → ℝ) :
    ∃ alpha H : ℝ, 0 < alpha ∧ alpha ≤ 1 ∧ 0 ≤ H ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
        |t - s| ≤ 1 →
        |canonicalGeneratorForcingRaw p c hM hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall)
              Uw Vw t x -
            canonicalGeneratorForcingRaw p c hM hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall)
              Uw Vw s x| ≤
          H * |t - s| ^ alpha := by
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  rcases
      wholeLineCauchyFluxSourceTrajectory_deriv_coMoving_time_holder_positive_window
        p c hM hT ha hab hbT u₀ hsmall htheta0 htheta1
          hzeta0 hzeta1 hrel hstrip with
    ⟨q, Hflux, hq0, hq1, hHflux, hflux⟩
  rcases
      exists_wholeLineCauchyBUCMildFixedPoint_coMoving_time_sqrt_holder_positive_window
        p c hM hT ha hab hbT u₀ hsmall htheta0 htheta1
          hzeta0 hzeta1 hrel hstrip with
    ⟨Hpop, hHpop, hpop⟩
  have hstripWindow : ∀ s ∈ Set.Icc a b, ∀ x,
      (wholeLineBUCTrajectoryExtend hT U s).1 x ∈ Set.Icc (0 : ℝ) M := by
    intro s hs x
    let zs : Set.Icc (0 : ℝ) T :=
      ⟨s, (ha.trans_le hs.1).le, hs.2.trans hbT⟩
    have hext : wholeLineBUCTrajectoryExtend hT U s = U zs :=
      wholeLineBUCTrajectoryExtend_eq hT U zs.2
    rw [hext]
    exact hstrip zs x
  let L : ℝ := reactionLip p.α M
  have hL : 0 ≤ L := reactionLip_nonneg p.hα hM
  let alpha : ℝ := min q (1 / 2 : ℝ)
  have halpha0 : 0 < alpha := by dsimp [alpha]; positivity
  have halpha1 : alpha ≤ 1 :=
    (min_le_left q (1 / 2 : ℝ)).trans hq1
  have halphaq : alpha ≤ q := min_le_left _ _
  have halphahalf : alpha ≤ (1 / 2 : ℝ) := min_le_right _ _
  let H : ℝ := |p.χ| * Hflux + L * Hpop
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨alpha, H, halpha0, halpha1, hH, ?_⟩
  intro s hs t ht x hdist
  let d : ℝ := |t - s|
  have hd0 : 0 ≤ d := abs_nonneg _
  have hd1 : d ≤ 1 := by simpa only [d] using hdist
  have hdq : d ^ q ≤ d ^ alpha :=
    Real.rpow_le_rpow_of_exponent_ge' hd0 hd1 halpha0.le halphaq
  have hdhalf : d ^ (1 / 2 : ℝ) ≤ d ^ alpha :=
    Real.rpow_le_rpow_of_exponent_ge' hd0 hd1 halpha0.le halphahalf
  let Ft : ℝ := deriv
    (wholeLineCauchyFluxSourceTrajectory p hM hT U t).1 (x + c * t)
  let Fs : ℝ := deriv
    (wholeLineCauchyFluxSourceTrajectory p hM hT U s).1 (x + c * s)
  let Rt : ℝ := reactionFun p.α
    ((wholeLineBUCTrajectoryExtend hT U t).1 (x + c * t))
  let Rs : ℝ := reactionFun p.α
    ((wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s))
  have hflux' : |Ft - Fs| ≤ Hflux * d ^ q := by
    simpa only [Ft, Fs, U, d] using hflux s hs t ht x hdist
  have hreactionBase : |Rt - Rs| ≤ L *
      |(wholeLineBUCTrajectoryExtend hT U t).1 (x + c * t) -
        (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)| := by
    simpa only [Rt, Rs, L] using
      (reaction_increment_abs_le p.hα hM
        (hstripWindow s hs (x + c * s))
        (hstripWindow t ht (x + c * t)))
  have hreaction : |Rt - Rs| ≤ L * Hpop * d ^ (1 / 2 : ℝ) := by
    calc
      |Rt - Rs| ≤ L *
          |(wholeLineBUCTrajectoryExtend hT U t).1 (x + c * t) -
            (wholeLineBUCTrajectoryExtend hT U s).1 (x + c * s)| :=
        hreactionBase
      _ ≤ L * (Hpop * d ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (by simpa only [U, d] using hpop s hs t ht x hdist) hL
      _ = L * Hpop * d ^ (1 / 2 : ℝ) := by ring
  calc
    |canonicalGeneratorForcingRaw p c hM hT U Uw Vw t x -
        canonicalGeneratorForcingRaw p c hM hT U Uw Vw s x| =
      |(-p.χ) * (Ft - Fs) + (Rt - Rs)| := by
        dsimp only [canonicalGeneratorForcingRaw, Ft, Fs, Rt, Rs]
        ring_nf
    _ ≤ |p.χ| * |Ft - Fs| + |Rt - Rs| := by
      simpa only [abs_mul, abs_neg] using
        abs_add_le ((-p.χ) * (Ft - Fs)) (Rt - Rs)
    _ ≤ |p.χ| * (Hflux * d ^ q) +
        L * Hpop * d ^ (1 / 2 : ℝ) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hflux' (abs_nonneg _)) hreaction
    _ ≤ |p.χ| * (Hflux * d ^ alpha) +
        L * Hpop * d ^ alpha := by gcongr
    _ = H * |t - s| ^ alpha := by
      dsimp [H, d]
      ring
/-- The canonical raw forcing is uniformly bounded on a compact positive
time window.  The only profile-side input is a bound for the stationary
flux derivative; all dynamic bounds are obtained from the canonical BUC
bootstrap. -/
theorem exists_canonicalGeneratorForcingRaw_uniform_bound_positive_window
    (p : CMParams) {M T a b theta zeta FD : ℝ} (c : ℝ)
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
    (hrel : zeta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    (Uw Vw : ℝ → ℝ) (hUwM : ∀ x, Uw x ∈ Set.Icc (0 : ℝ) M)
    (hFD : 0 ≤ FD)
    (hwaveFlux : ∀ x,
      |deriv (fun y => Uw y ^ p.m * deriv Vw y) x| ≤ FD) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ s ∈ Set.Icc a b, ∀ x : ℝ,
        |canonicalGeneratorForcingRaw p c hM hT
          (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall)
          Uw Vw s x| ≤ D := by
  let Uc : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  have hstripWindow : ∀ s ∈ Set.Icc a b, ∀ x,
      (wholeLineBUCTrajectoryExtend hT Uc s).1 x ∈ Set.Icc (0 : ℝ) M := by
    intro s hs x
    let zs : Set.Icc (0 : ℝ) T :=
      ⟨s, (ha.trans_le hs.1).le, hs.2.trans hbT⟩
    have hext : wholeLineBUCTrajectoryExtend hT Uc s = Uc zs :=
      wholeLineBUCTrajectoryExtend_eq hT Uc zs.2
    rw [hext]
    exact hstrip zs x
  rcases wholeLineCauchyFluxSourceTrajectory_deriv_holder_positive_window
      p hM hT ha hab hbT u₀ hsmall htheta0 htheta1
        hzeta0 hzeta1 hrel hstripWindow with
    ⟨rho, Hflux, hrho0, _hrho1, hHflux, hfluxHolder⟩
  let MF : ℝ := M ^ p.m * M ^ p.γ
  have hMF : 0 ≤ MF := by dsimp [MF]; positivity
  let Dflux : ℝ := Hflux + 2 * MF
  have hDflux : 0 ≤ Dflux := by dsimp [Dflux]; positivity
  have hdynamicFlux : ∀ s ∈ Set.Icc a b, ∀ x,
      |deriv (wholeLineCauchyFluxSourceTrajectory p hM hT Uc s).1 x| ≤
        Dflux := by
    intro s hs x
    have hsourceBound : ∀ y,
        |(wholeLineCauchyFluxSourceTrajectory p hM hT Uc s).1 y| ≤ MF := by
      intro y
      exact (WholeLineBUC.abs_apply_le_norm
        (wholeLineCauchyFluxSourceTrajectory p hM hT Uc s) y).trans
        (by
          simpa [MF, wholeLineCauchyFluxSourceTrajectory] using
            wholeLineCauchyTruncatedFluxBUC_norm_le p hM
              (wholeLineBUCTrajectoryExtend hT Uc s))
    have hsourceDiff : ∀ y, DifferentiableAt ℝ
        (wholeLineCauchyFluxSourceTrajectory p hM hT Uc s).1 y := by
      intro y
      let zs : Set.Icc (0 : ℝ) T :=
        ⟨s, (ha.trans_le hs.1).le, hs.2.trans hbT⟩
      have hstripS : ∀ q, (Uc zs).1 q ∈ Set.Icc (0 : ℝ) M := by
        intro q
        exact hstrip zs q
      exact (wholeLineCauchyFluxSourceTrajectory_slice_hasDerivAt_positive
        p hM hT u₀ hsmall zs (ha.trans_le hs.1) hstripS y).differentiableAt
    exact deriv_abs_le_of_bounded_of_deriv_holder hHflux hrho0
      hsourceBound hsourceDiff (hfluxHolder s hs) x
  let R : ℝ := M * (1 + M ^ p.α)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hdynamicReaction : ∀ s ∈ Set.Icc a b, ∀ x,
      |reactionFun p.α
        ((wholeLineBUCTrajectoryExtend hT Uc s).1 x)| ≤ R := by
    intro s hs x
    simpa only [wholeLineLogisticSource, R] using
      wholeLineLogisticSource_abs_le p hM (hstripWindow s hs) x
  have hwaveReaction : ∀ x, |reactionFun p.α (Uw x)| ≤ R := by
    intro x
    simpa only [wholeLineLogisticSource, R] using
      wholeLineLogisticSource_abs_le p hM hUwM x
  let D : ℝ := |p.χ| * (Dflux + FD) + 2 * R
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro s hs x
  let Fc : ℝ := deriv
    (wholeLineCauchyFluxSourceTrajectory p hM hT Uc s).1 (x + c * s)
  let Fw : ℝ := deriv (fun y => Uw y ^ p.m * deriv Vw y) x
  let Rc : ℝ := reactionFun p.α
    ((wholeLineBUCTrajectoryExtend hT Uc s).1 (x + c * s))
  let Rw : ℝ := reactionFun p.α (Uw x)
  have hfluxAbs : |Fc - Fw| ≤ Dflux + FD := by
    calc
      |Fc - Fw| ≤ |Fc| + |Fw| := abs_sub _ _
      _ ≤ Dflux + FD := add_le_add
        (hdynamicFlux s hs (x + c * s)) (hwaveFlux x)
  have hreactionAbs : |Rc - Rw| ≤ 2 * R := by
    calc
      |Rc - Rw| ≤ |Rc| + |Rw| := abs_sub _ _
      _ ≤ R + R := add_le_add
        (hdynamicReaction s hs (x + c * s)) (hwaveReaction x)
      _ = 2 * R := by ring
  calc
    |canonicalGeneratorForcingRaw p c hM hT Uc Uw Vw s x| =
        |(-p.χ) * (Fc - Fw) + (Rc - Rw)| := by
          rfl
    _ ≤ |p.χ| * |Fc - Fw| + |Rc - Rw| := by
      simpa only [abs_mul, abs_neg] using
        abs_add_le ((-p.χ) * (Fc - Fw)) (Rc - Rw)
    _ ≤ |p.χ| * (Dflux + FD) + 2 * R :=
      add_le_add
        (mul_le_mul_of_nonneg_left hfluxAbs (abs_nonneg _)) hreactionAbs
    _ = D := by rfl
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem weightedMovingHeat_conjugation_kernel_identity
    {t : ℝ} (ht : 0 < t) (eta c x y : ℝ) :
    Real.exp (eta * x) * heatKernel t (x + c * t - y) =
      weightedMovingHeatGrowth eta c t *
        (weightedMovingHeatMarkovKernel eta c t x y *
          Real.exp (eta * y)) := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hexponent :
      eta * x + -(x + c * t - y) ^ 2 / (4 * t) =
        (eta ^ 2 - c * eta) * t +
          (-(x + (c - 2 * eta) * t - y) ^ 2 / (4 * t) + eta * y) := by
    field_simp [ht0]
    ring
  unfold weightedMovingHeatGrowth weightedMovingHeatMarkovKernel heatKernel
  calc
    Real.exp (eta * x) *
        (1 / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(x + c * t - y) ^ 2 / (4 * t))) =
        (1 / Real.sqrt (4 * Real.pi * t)) *
          Real.exp
            (eta * x + -(x + c * t - y) ^ 2 / (4 * t)) := by
      rw [Real.exp_add]
      ring
    _ = (1 / Real.sqrt (4 * Real.pi * t)) *
        Real.exp ((eta ^ 2 - c * eta) * t +
          (-(x + (c - 2 * eta) * t - y) ^ 2 / (4 * t) +
            eta * y)) := by rw [hexponent]
    _ = Real.exp ((eta ^ 2 - c * eta) * t) *
        (1 / Real.sqrt (4 * Real.pi * t) *
          Real.exp (-(x + (c - 2 * eta) * t - y) ^ 2 / (4 * t)) *
            Real.exp (eta * y)) := by
      rw [Real.exp_add, Real.exp_add]
      ring
 theorem weighted_raw_difference_sq_integrable
    {eta : ℝ} {u₂ u₁ : ℝ → ℝ}
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |u₂ x - u₁ x| ^ 2)) :
    Integrable (fun x =>
      (Real.exp (eta * x) * (u₂ x - u₁ x)) ^ 2) := by
  refine hclose.congr (Eventually.of_forall fun x => ?_)
  change Real.exp (2 * eta * x) * |u₂ x - u₁ x| ^ 2 =
    (Real.exp (eta * x) * (u₂ x - u₁ x)) ^ 2
  symm
  rw [mul_pow, sq_abs, show Real.exp (eta * x) ^ 2 =
      Real.exp (2 * eta * x) by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring]
 theorem weighted_raw_difference_sq_integral_eq
    {eta : ℝ} {u₂ u₁ : ℝ → ℝ} :
    (∫ x : ℝ, (Real.exp (eta * x) * (u₂ x - u₁ x)) ^ 2) =
      ∫ x : ℝ, Real.exp (2 * eta * x) * |u₂ x - u₁ x| ^ 2 := by
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (Real.exp (eta * x) * (u₂ x - u₁ x)) ^ 2 =
      Real.exp (2 * eta * x) * |u₂ x - u₁ x| ^ 2
    rw [mul_pow, sq_abs, show Real.exp (eta * x) ^ 2 =
        Real.exp (2 * eta * x) by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring]
/-- Operator bound 6.  The reaction difference is a bounded multiplication
operator on the weighted space. -/
theorem weighted_reaction_difference_L2eta_bounded
    (p : CMParams) {M eta : ℝ} (hM : 0 ≤ M)
    {u₂ u₁ : ℝ → ℝ}
    (hu₂ : IsCUnifBdd u₂) (hu₁ : IsCUnifBdd u₁)
    (hu₂_mem : ∀ x, u₂ x ∈ Set.Icc (0 : ℝ) M)
    (hu₁_mem : ∀ x, u₁ x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |u₂ x - u₁ x| ^ 2)) :
    Integrable
        (fun x => weightedReactionDifference p eta u₂ u₁ x ^ 2) ∧
      (∫ x : ℝ, weightedReactionDifference p eta u₂ u₁ x ^ 2) ≤
        reactionLip p.α M ^ 2 *
          ∫ x : ℝ,
            Real.exp (2 * eta * x) * |u₂ x - u₁ x| ^ 2 := by
  let q : ℝ → ℝ := fun x =>
    Real.exp (eta * x) * (u₂ x - u₁ x)
  have hq : Integrable (fun x => q x ^ 2) := by
    simpa [q] using weighted_raw_difference_sq_integrable hclose
  have hL0 := reactionLip_nonneg p.hα hM
  have hpoint : ∀ x,
      |weightedReactionDifference p eta u₂ u₁ x| ≤
        reactionLip p.α M * |q x| := by
    intro x
    have hr := reaction_increment_abs_le p.hα hM
      (hu₁_mem x) (hu₂_mem x)
    unfold weightedReactionDifference
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    dsimp [q]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (eta * x) *
          |reactionFun p.α (u₂ x) - reactionFun p.α (u₁ x)| ≤
          Real.exp (eta * x) *
            (reactionLip p.α M * |u₂ x - u₁ x|) :=
        mul_le_mul_of_nonneg_left hr (Real.exp_nonneg _)
      _ = reactionLip p.α M *
          (Real.exp (eta * x) * |u₂ x - u₁ x|) := by ring
  have hpoint_sq : ∀ x,
      weightedReactionDifference p eta u₂ u₁ x ^ 2 ≤
        reactionLip p.α M ^ 2 * q x ^ 2 := by
    intro x
    have hs := (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg hL0 (abs_nonneg _))).2 (hpoint x)
    simpa [sq_abs, mul_pow] using hs
  have hdom : Integrable (fun x =>
      reactionLip p.α M ^ 2 * q x ^ 2) :=
    hq.const_mul _
  have hout_meas : AEStronglyMeasurable
      (fun x => weightedReactionDifference p eta u₂ u₁ x ^ 2) := by
    have hr₂ : Continuous (fun x => reactionFun p.α (u₂ x)) :=
      (continuous_reactionFun
        (le_trans zero_le_one p.hα)).comp hu₂.1
    have hr₁ : Continuous (fun x => reactionFun p.α (u₁ x)) :=
      (continuous_reactionFun
        (le_trans zero_le_one p.hα)).comp hu₁.1
    have hexp : Continuous (fun x : ℝ => Real.exp (eta * x)) := by
      fun_prop
    exact ((hexp.mul (hr₂.sub hr₁)).pow 2).aestronglyMeasurable
  have hout : Integrable
      (fun x => weightedReactionDifference p eta u₂ u₁ x ^ 2) := by
    refine Integrable.mono' hdom hout_meas ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint_sq x
  refine ⟨hout, ?_⟩
  calc
    (∫ x : ℝ, weightedReactionDifference p eta u₂ u₁ x ^ 2) ≤
        ∫ x : ℝ, reactionLip p.α M ^ 2 * q x ^ 2 :=
      integral_mono hout hdom hpoint_sq
    _ = reactionLip p.α M ^ 2 * ∫ x : ℝ, q x ^ 2 := by
      rw [integral_const_mul]
    _ = reactionLip p.α M ^ 2 *
        ∫ x : ℝ,
          Real.exp (2 * eta * x) * |u₂ x - u₁ x| ^ 2 := by
      rw [weighted_raw_difference_sq_integral_eq]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A concrete square-integral modulus is an unsquared modulus for the
canonical `L²` section. -/
theorem wholeLineRealL2Section_norm_sub_le_of_integral_sub_sq_le_modulus
    {g : ℝ → ℝ → ℝ}
    (hg_meas : ∀ q, AEStronglyMeasurable (g q) volume)
    (hg_sq : ∀ q, Integrable (fun x => g q x ^ 2) volume)
    {s t C rho : ℝ} (hC : 0 ≤ C) (hrho : 0 ≤ rho)
    (hbound : (∫ x : ℝ, (g s x - g t x) ^ 2) ≤ C * rho ^ 2) :
    ‖wholeLineRealL2Section g hg_meas hg_sq s -
        wholeLineRealL2Section g hg_meas hg_sq t‖ ≤ Real.sqrt C * rho := by
  have hnorm := wholeLineRealL2Section_norm_sub_sq g hg_meas hg_sq s t
  have hsqrt : (Real.sqrt C) ^ 2 = C := Real.sq_sqrt hC
  have hright : 0 ≤ Real.sqrt C * rho :=
    mul_nonneg (Real.sqrt_nonneg C) hrho
  apply (sq_le_sq₀ (norm_nonneg _) hright).mp
  rw [hnorm]
  calc
    (∫ x : ℝ, (g s x - g t x) ^ 2) ≤ C * rho ^ 2 := hbound
    _ = (Real.sqrt C * rho) ^ 2 := by rw [mul_pow, hsqrt]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Exponentially conjugating the moving modified heat semigroup gives the
weighted moving heat operator, including the semigroup damping factor. -/
theorem exp_mul_movingFrameHeatOp_eq_weightedMovingHeatEta
    {eta c t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ) :
    Real.exp (eta * x) *
        movingFrameHeatOp c t f x =
      Real.exp (-t) *
        weightedMovingHeatEta eta c t
          (fun y => Real.exp (eta * y) * f y) x := by
  unfold movingFrameHeatOp wholeLineCauchyHeatOp
    modifiedSemigroup heatSemigroup
    weightedMovingHeatEta
  rw [show Real.exp (eta * x) *
      (Real.exp (-t) *
        ∫ y : ℝ, heatKernel t (x + c * t - y) * f y) =
      Real.exp (-t) *
        (Real.exp (eta * x) *
          ∫ y : ℝ, heatKernel t (x + c * t - y) * f y) by ring]
  congr 1
  conv_lhs => rw [← integral_const_mul]
  conv_rhs => rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hk := weightedMovingHeat_conjugation_kernel_identity ht eta c x y
  calc
    Real.exp (eta * x) * (heatKernel t (x + c * t - y) * f y) =
        (Real.exp (eta * x) * heatKernel t (x + c * t - y)) * f y := by
          ring
    _ = (weightedMovingHeatGrowth eta c t *
        (weightedMovingHeatMarkovKernel eta c t x y *
          Real.exp (eta * y))) * f y := by rw [hk]
    _ = weightedMovingHeatGrowth eta c t *
        (weightedMovingHeatMarkovKernel eta c t x y *
          (Real.exp (eta * y) * f y)) := by ring
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- The formal weighted second derivative is continuous under the same `C²`
slice hypotheses already consumed by the diffusion identity. -/
theorem weightedPopulationXX_continuous
    {eta t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (u t)) (hU2 : ContDiff ℝ 2 U) :
    Continuous (weightedPopulationXX eta u U t) := by
  have hWcont : Continuous (weightedPopulation eta u U t) := by
    unfold weightedPopulation
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul
        (hu2.continuous.sub hU2.continuous)
  have hexp : Continuous (fun x : ℝ => Real.exp (eta * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hud : Continuous (deriv (u t)) :=
    hu2.continuous_deriv (by norm_num)
  have hUd : Continuous (deriv U) :=
    hU2.continuous_deriv (by norm_num)
  have hu2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (u t) := by
    exact hu2
  have hU2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) U := by
    exact hU2
  have hudd : Continuous (deriv (deriv (u t))) :=
    ((contDiff_succ_iff_deriv.mp hu2').2.2).continuous_deriv (by norm_num)
  have hUdd : Continuous (deriv (deriv U)) :=
    ((contDiff_succ_iff_deriv.mp hU2').2.2).continuous_deriv (by norm_num)
  have hiteru : Continuous (fun x => iteratedDeriv 2 (u t) x) := by
    have hsimpa := hudd; simp only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ] at hsimpa ⊢;
    exact hsimpa
  have hiterU : Continuous (fun x => iteratedDeriv 2 U x) := by
    have hsimpa := hUdd; simp only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ] at hsimpa ⊢;
    exact hsimpa
  unfold weightedPopulationXX
  exact ((continuous_const.mul hWcont).add
      (((continuous_const.mul hexp).mul (hud.sub hUd)))).add
    (hexp.mul (hiteru.sub hiterU))
/-- The weighted closeness integral is exactly the square integral of the
formal weighted population perturbation. -/
theorem weightedPopulation_sq_integrable_of_weighted_difference
    {eta t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |u t x - U x| ^ 2)) :
    Integrable (fun x =>
      (weightedPopulation eta u U t x) ^ 2) := by
  refine hclose.congr (Eventually.of_forall fun x => ?_)
  change Real.exp (2 * eta * x) * |u t x - U x| ^ 2 =
    (Real.exp (eta * x) * (u t x - U x)) ^ 2
  rw [mul_pow, sq_abs]
  congr 1
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring
/-- **Reduction of `hdiff_int`.**  Weighted closeness supplies the `W²`
factor, while an independently established weighted `Wₓₓ²` estimate supplies
the second factor.  Continuous `C²` representatives then make `W * Wₓₓ`
integrable by the whole-line Young inequality.

The genuinely analytic remaining premise is `hWxx2`; this theorem does not
claim to produce it from unweighted pointwise regularity. -/
theorem weightedPopulation_mul_XX_integrable_of_XX_sq
    {eta t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (u t)) (hU2 : ContDiff ℝ 2 U)
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |u t x - U x| ^ 2))
    (hWxx2 : Integrable (fun x =>
      (weightedPopulationXX eta u U t x) ^ 2)) :
    Integrable (fun x =>
      weightedPopulation eta u U t x *
        weightedPopulationXX eta u U t x) := by
  have hW2 := weightedPopulation_sq_integrable_of_weighted_difference
    hclose
  have hWcont : Continuous (weightedPopulation eta u U t) := by
    unfold weightedPopulation
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul
        (hu2.continuous.sub hU2.continuous)
  exact integrable_mul_of_sq_integrable_of_continuous
    hWcont (weightedPopulationXX_continuous hu2 hU2) hW2 hWxx2
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
open scoped Nat NNReal ContDiff
noncomputable section
namespace Chemotaxis.Paper1
/-- Operator-norm bound for the concrete positive-time realization. -/
theorem weightedMovingHeatL2CLM_norm_le
    {eta c t : ℝ} (ht : 0 < t) :
    ‖weightedMovingHeatL2CLM eta c t ht‖ ≤
      weightedMovingHeatGrowth eta c t := by
  exact LinearMap.mkContinuous_norm_le _ (Real.exp_nonneg _)
    (weightedMovingHeatL2Fun_norm_le ht)
theorem weightedMovingHeatL2Semigroup_of_pos
    {eta c t : ℝ} (ht : 0 < t) :
    weightedMovingHeatL2Semigroup eta c t =
      weightedMovingHeatL2CLM eta c t ht := by
  simp only [weightedMovingHeatL2Semigroup, dif_pos ht]
theorem weightedMovingHeatL2Semigroup_norm_le_of_pos
    {eta c t : ℝ} (ht : 0 < t) :
    ‖weightedMovingHeatL2Semigroup eta c t‖ ≤
      weightedMovingHeatGrowth eta c t := by
  rw [weightedMovingHeatL2Semigroup_of_pos ht]
  exact weightedMovingHeatL2CLM_norm_le ht
/-- The translated Markov kernels compose with addition of the two positive
times.  The drift translation is additive, so this is exactly the ordinary
Gaussian convolution identity. -/
theorem weightedMovingHeatMarkovKernel_convolution_add
    {eta c r q x z : ℝ} (hr : 0 < r) (hq : 0 < q) :
    (∫ y : ℝ,
        weightedMovingHeatMarkovKernel eta c r x y *
          weightedMovingHeatMarkovKernel eta c q y z) =
      weightedMovingHeatMarkovKernel eta c (r + q) x z := by
  unfold weightedMovingHeatMarkovKernel
  rw [show (fun y : ℝ =>
      heatKernel r (x + (c - 2 * eta) * r - y) *
        heatKernel q (y + (c - 2 * eta) * q - z)) =
      fun y : ℝ =>
        heatKernel r ((x + (c - 2 * eta) * r) - y) *
          heatKernel q (y - (z - (c - 2 * eta) * q)) by
    funext y
    congr 2; ring]
  rw [heatKernel_convolution_add hr hq]
  congr 1
  ring
/-- The double kernel occurring in the positive-time composition is
absolutely integrable for every `L²` datum.  This is the Fubini input that
lets the concrete kernel identity descend to `WholeLineRealL2`. -/
theorem weightedMovingHeatMarkovKernel_comp_integrable
    {eta c r q x : ℝ} (hr : 0 < r) (hq : 0 < q)
    (Z : WholeLineRealL2) :
    Integrable
      (fun p : ℝ × ℝ =>
        weightedMovingHeatMarkovKernel eta c r x p.1 *
          weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2)
      (volume.prod volume) := by
  let J : ℝ × ℝ → ℝ := fun p =>
    weightedMovingHeatMarkovKernel eta c r x p.1 *
      weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2
  have hJmeas : AEStronglyMeasurable J (volume.prod volume) := by
    apply Measurable.aestronglyMeasurable
    dsimp [J]
    exact (((weightedMovingHeatMarkovKernel_measurable eta c r).comp
        (measurable_const.prodMk measurable_fst)).mul
      ((weightedMovingHeatMarkovKernel_measurable eta c q).comp
        (measurable_fst.prodMk measurable_snd))).mul
      ((Lp.stronglyMeasurable Z).measurable.comp measurable_snd)
  have hsum : 0 < r + q := add_pos hr hq
  have hsections : ∀ z : ℝ, Integrable (fun y : ℝ => J (y, z)) := by
    intro z
    have hbound : ∀ y : ℝ,
        |weightedMovingHeatMarkovKernel eta c q y z * Z z| ≤
          (1 / Real.sqrt (4 * Real.pi * q)) * |Z z| := by
      intro y
      rw [abs_mul, abs_of_nonneg
        (weightedMovingHeatMarkovKernel_nonneg hq eta c y z)]
      exact mul_le_mul_of_nonneg_right
        (by
          unfold weightedMovingHeatMarkovKernel
          exact heatKernel_pointwise_bound hq _)
        (abs_nonneg _)
    have hmeas : AEStronglyMeasurable
        (fun y : ℝ =>
          weightedMovingHeatMarkovKernel eta c q y z * Z z) volume := by
      apply Measurable.aestronglyMeasurable
      exact ((weightedMovingHeatMarkovKernel_measurable eta c q).comp
        (measurable_id.prodMk measurable_const)).mul measurable_const
    simpa [J, mul_assoc] using
      (weightedMovingHeatMarkovKernel_row_integrable hr eta c x).mul_bdd
        hmeas (by
          simpa [Real.norm_eq_abs] using
            (Filter.Eventually.of_forall hbound))
  have hnorm_sections :
      (fun z : ℝ => ∫ y : ℝ, ‖J (y, z)‖) =
        fun z : ℝ =>
          ‖weightedMovingHeatMarkovKernel eta c (r + q) x z * Z z‖ := by
    funext z
    calc
      (∫ y : ℝ, ‖J (y, z)‖) =
          |Z z| *
            (∫ y : ℝ,
              weightedMovingHeatMarkovKernel eta c r x y *
                weightedMovingHeatMarkovKernel eta c q y z) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        rw [Real.norm_eq_abs]
        dsimp [J]
        rw [abs_mul, abs_mul,
          abs_of_nonneg
            (weightedMovingHeatMarkovKernel_nonneg hr eta c x y),
          abs_of_nonneg
            (weightedMovingHeatMarkovKernel_nonneg hq eta c y z)]
        ring
      _ = |Z z| *
          weightedMovingHeatMarkovKernel eta c (r + q) x z := by
        rw [weightedMovingHeatMarkovKernel_convolution_add hr hq]
      _ = ‖weightedMovingHeatMarkovKernel eta c (r + q) x z * Z z‖ := by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg
            (weightedMovingHeatMarkovKernel_nonneg hsum eta c x z)]
        ring
  refine (integrable_prod_iff' hJmeas).2
    ⟨Filter.Eventually.of_forall hsections, ?_⟩
  rw [hnorm_sections]
  exact (weightedMovingHeatMarkovKernel_mul_integrable hsum x Z).norm
/-- Positive-time semigroup law for the concrete `L²` heat operators. -/
theorem weightedMovingHeatL2CLM_comp_add
    {eta c r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    (weightedMovingHeatL2CLM eta c r hr).comp
        (weightedMovingHeatL2CLM eta c q hq) =
      weightedMovingHeatL2CLM eta c (r + q) (add_pos hr hq) := by
  ext Z
  simp only [ContinuousLinearMap.comp_apply, weightedMovingHeatL2CLM_apply]
  have houter := weightedMovingHeatL2Fun_coe_ae
    (eta := eta) (c := c) hr
    (weightedMovingHeatL2Fun eta c q hq Z)
  have hinner := weightedMovingHeatL2Fun_coe_ae
    (eta := eta) (c := c) hq Z
  have hright := weightedMovingHeatL2Fun_coe_ae
    (eta := eta) (c := c) (add_pos hr hq) Z
  filter_upwards [houter, hright] with x hxOuter hxRight
  rw [hxOuter, hxRight]
  unfold weightedMovingHeatEta
  have hreplace :
      (∫ y : ℝ,
          weightedMovingHeatMarkovKernel eta c r x y *
            ((weightedMovingHeatL2Fun eta c q hq Z : WholeLineRealL2) :
              ℝ → ℝ) y) =
        ∫ y : ℝ,
          weightedMovingHeatMarkovKernel eta c r x y *
            weightedMovingHeatEta eta c q (Z : ℝ → ℝ) y := by
    apply integral_congr_ae
    filter_upwards [hinner] with y hy
    rw [hy]
  rw [hreplace]
  unfold weightedMovingHeatEta
  let J : ℝ × ℝ → ℝ := fun p =>
    weightedMovingHeatMarkovKernel eta c r x p.1 *
      weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun y z : ℝ => J (y, z))
    (weightedMovingHeatMarkovKernel_comp_integrable
      (eta := eta) (c := c) (x := x) hr hq Z)
  rw [show
      (∫ y : ℝ,
          weightedMovingHeatMarkovKernel eta c r x y *
            (weightedMovingHeatGrowth eta c q *
              ∫ z : ℝ,
                weightedMovingHeatMarkovKernel eta c q y z * Z z)) =
        weightedMovingHeatGrowth eta c q *
          ∫ y : ℝ, ∫ z : ℝ, J (y, z) by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [show
        (∫ z : ℝ, J (y, z)) =
          weightedMovingHeatMarkovKernel eta c r x y *
            ∫ z : ℝ,
              weightedMovingHeatMarkovKernel eta c q y z * Z z by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      dsimp [J]
      ring]
    ring]
  rw [hswap]
  rw [show
      (∫ z : ℝ, ∫ y : ℝ, J (y, z)) =
        ∫ z : ℝ,
          weightedMovingHeatMarkovKernel eta c (r + q) x z * Z z by
    apply integral_congr_ae
    filter_upwards with z
    dsimp [J]
    rw [integral_mul_const,
      weightedMovingHeatMarkovKernel_convolution_add hr hq]]
  rw [show weightedMovingHeatGrowth eta c r *
      (weightedMovingHeatGrowth eta c q *
        ∫ z : ℝ,
          weightedMovingHeatMarkovKernel eta c (r + q) x z * Z z) =
      weightedMovingHeatGrowth eta c (r + q) *
        ∫ z : ℝ,
          weightedMovingHeatMarkovKernel eta c (r + q) x z * Z z by
    unfold weightedMovingHeatGrowth
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring]
/-- Semigroup law in the totalized nonnegative-time interface. -/
theorem weightedMovingHeatL2Semigroup_add
    {eta c r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) :
    (weightedMovingHeatL2Semigroup eta c r).comp
        (weightedMovingHeatL2Semigroup eta c q) =
      weightedMovingHeatL2Semigroup eta c (r + q) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [weightedMovingHeatL2Semigroup_zero, zero_add]
    rfl
  rcases hq.eq_or_lt with rfl | hq
  · simp only [weightedMovingHeatL2Semigroup_zero, add_zero]
    rfl
  rw [weightedMovingHeatL2Semigroup_of_pos hr,
    weightedMovingHeatL2Semigroup_of_pos hq,
    weightedMovingHeatL2Semigroup_of_pos (add_pos hr hq)]
  exact weightedMovingHeatL2CLM_comp_add hr hq
/-- At positive time the weighted moving flow is the ordinary BUC heat flow,
evaluated at the drifted point and multiplied by the conjugation growth. -/
theorem weightedMovingHeatEta_eq_growth_heatBUCTotal_shift
    {eta c t : ℝ} (ht : 0 < t) (g : WholeLineBUC) (x : ℝ) :
    weightedMovingHeatEta eta c t (g.1 : ℝ → ℝ) x =
      weightedMovingHeatGrowth eta c t *
        (wholeLineHeatBUCTotal t g).1
          (x + (c - 2 * eta) * t) := by
  simp only [wholeLineHeatBUCTotal, dif_pos ht, wholeLineHeatBUC_apply]
  unfold weightedMovingHeatEta weightedMovingHeatMarkovKernel heatSemigroup
  rfl
/-- Uniform pointwise control of the weighted moving heat error on a
Lipschitz BUC datum. -/
theorem weightedMovingHeatEta_sub_le_bucErrorBound
    {eta c t : ℝ} (ht : 0 < t) {C : NNReal} {g : WholeLineBUC}
    (hg : LipschitzWith C (g.1 : ℝ → ℝ)) (x : ℝ) :
    |weightedMovingHeatEta eta c t (g.1 : ℝ → ℝ) x - g.1 x| ≤
      weightedMovingHeatBUCErrorBound eta c C g t := by
  let d : ℝ := c - 2 * eta
  let H : WholeLineBUC := wholeLineHeatBUCTotal t g
  let a : ℝ := weightedMovingHeatGrowth eta c t
  have ha : 0 ≤ a := by
    dsimp [a, weightedMovingHeatGrowth]
    positivity
  have hheat : |H.1 (x + d * t) - g.1 (x + d * t)| ≤ dist H g := by
    calc
      |H.1 (x + d * t) - g.1 (x + d * t)| =
          |(H - g).1 (x + d * t)| := rfl
      _ ≤ ‖H - g‖ := WholeLineBUC.abs_apply_le_norm (H - g) _
      _ = dist H g := (WholeLineBUC.dist_eq_norm_sub H g).symm
  have hshift : |g.1 (x + d * t) - g.1 x| ≤ (C : ℝ) * |d * t| := by
    simpa [Real.dist_eq] using hg.dist_le_mul (x + d * t) x
  have hgx : |g.1 x| ≤ ‖g‖ := WholeLineBUC.abs_apply_le_norm g x
  rw [weightedMovingHeatEta_eq_growth_heatBUCTotal_shift ht]
  change |a * H.1 (x + d * t) - g.1 x| ≤ _
  have hdecomp :
      a * H.1 (x + d * t) - g.1 x =
        a * (H.1 (x + d * t) - g.1 (x + d * t)) +
          a * (g.1 (x + d * t) - g.1 x) +
            (a - 1) * g.1 x := by ring
  rw [hdecomp]
  calc
    |a * (H.1 (x + d * t) - g.1 (x + d * t)) +
          a * (g.1 (x + d * t) - g.1 x) + (a - 1) * g.1 x| ≤
        |a * (H.1 (x + d * t) - g.1 (x + d * t))| +
          |a * (g.1 (x + d * t) - g.1 x)| +
            |(a - 1) * g.1 x| := by
      calc
        _ ≤ |a * (H.1 (x + d * t) - g.1 (x + d * t)) +
              a * (g.1 (x + d * t) - g.1 x)| +
              |(a - 1) * g.1 x| := abs_add_le _ _
        _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
    _ = a * |H.1 (x + d * t) - g.1 (x + d * t)| +
          a * |g.1 (x + d * t) - g.1 x| + |a - 1| * |g.1 x| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha]
    _ ≤ a * dist H g + a * ((C : ℝ) * |d * t|) +
          |a - 1| * ‖g‖ := by
      gcongr
    _ = weightedMovingHeatBUCErrorBound eta c C g t := by
      dsimp [weightedMovingHeatBUCErrorBound, a, H, d]
      ring
/-- The preceding uniform error majorant tends to zero at time zero. -/
theorem weightedMovingHeatBUCErrorBound_tendsto_zero
    (eta c : ℝ) (C : NNReal) (g : WholeLineBUC) :
    Tendsto (weightedMovingHeatBUCErrorBound eta c C g) (𝓝 0) (𝓝 0) := by
  have hgrowth : ContinuousAt (weightedMovingHeatGrowth eta c) 0 := by
    unfold weightedMovingHeatGrowth
    fun_prop
  have hheat : ContinuousAt
      (fun t : ℝ => dist (wholeLineHeatBUCTotal t g) g) 0 :=
    (wholeLineHeatBUCTotal_continuousAt_zero g).dist continuousAt_const
  have hshift : ContinuousAt
      (fun t : ℝ => (C : ℝ) * |(c - 2 * eta) * t|) 0 := by
    fun_prop
  have habsGrowth : ContinuousAt
      (fun t : ℝ => |weightedMovingHeatGrowth eta c t - 1|) 0 := by
    fun_prop
  have hcont : ContinuousAt
      (weightedMovingHeatBUCErrorBound eta c C g) 0 :=
    (hgrowth.mul (hheat.add hshift)).add
      (habsGrowth.mul continuousAt_const)
  convert hcont.tendsto using 1
  simp [weightedMovingHeatBUCErrorBound, weightedMovingHeatGrowth]
/-- The concrete weighted heat integral only depends on the a.e. class of
its datum. -/
theorem weightedMovingHeatEta_congr_ae
    {eta c t : ℝ} {f g : ℝ → ℝ} (hfg : f =ᵐ[volume] g) (x : ℝ) :
    weightedMovingHeatEta eta c t f x =
      weightedMovingHeatEta eta c t g x := by
  unfold weightedMovingHeatEta
  congr 1
  apply integral_congr_ae
  filter_upwards [hfg] with y hy
  rw [hy]
/-- Pairing control for an `L²` class represented by an integrable Lipschitz
BUC function.  This is the compact-core estimate used in the density
argument for strong continuity. -/
theorem weightedMovingHeatL2Semigroup_inner_error_le_of_bucRep
    {eta c t : ℝ} (ht : 0 < t) {C : NNReal}
    (Z : WholeLineRealL2) (g : WholeLineBUC)
    (hrep : (Z : ℝ → ℝ) =ᵐ[volume] (g.1 : ℝ → ℝ))
    (hg : LipschitzWith C (g.1 : ℝ → ℝ))
    (hg_int : Integrable (g.1 : ℝ → ℝ)) :
    |⟪weightedMovingHeatL2Semigroup eta c t Z, Z⟫ - ‖Z‖ ^ 2| ≤
      weightedMovingHeatBUCErrorBound eta c C g t *
        ∫ x : ℝ, |g.1 x| := by
  let S : WholeLineRealL2 := weightedMovingHeatL2Semigroup eta c t Z
  let E : ℝ := weightedMovingHeatBUCErrorBound eta c C g t
  have hSrep : (S : ℝ → ℝ) =ᵐ[volume]
      weightedMovingHeatEta eta c t (Z : ℝ → ℝ) := by
    dsimp [S]
    rw [weightedMovingHeatL2Semigroup_of_pos ht]
    exact weightedMovingHeatL2Fun_coe_ae ht Z
  have hprod : Integrable (fun x : ℝ =>
      g.1 x * weightedMovingHeatEta eta c t (Z : ℝ → ℝ) x) := by
    have hmul := (Lp.memLp Z).integrable_mul (Lp.memLp S)
    exact hmul.congr (hrep.mul hSrep)
  have hself : Integrable (fun x : ℝ => g.1 x * g.1 x) := by
    have hmul := (Lp.memLp Z).integrable_mul (Lp.memLp Z)
    exact hmul.congr (hrep.mul hrep)
  have hZS := wholeLineIntegral_mul_eq_inner_of_aeEq Z S hrep hSrep
  have hZZ := wholeLineIntegral_mul_eq_inner_of_aeEq Z Z hrep hrep
  have heq :
      ⟪S, Z⟫ - ‖Z‖ ^ 2 =
        ∫ x : ℝ, g.1 x *
          (weightedMovingHeatEta eta c t (g.1 : ℝ → ℝ) x - g.1 x) := by
    rw [real_inner_comm, ← hZS, ← real_inner_self_eq_norm_sq, ← hZZ,
      ← integral_sub hprod hself]
    apply integral_congr_ae
    filter_upwards with x
    rw [weightedMovingHeatEta_congr_ae hrep x]
    ring
  rw [show weightedMovingHeatL2Semigroup eta c t Z = S from rfl, heq]
  calc
    |∫ x : ℝ, g.1 x *
          (weightedMovingHeatEta eta c t (g.1 : ℝ → ℝ) x - g.1 x)| ≤
        ∫ x : ℝ, E * |g.1 x| := by
      change ‖∫ x : ℝ, g.1 x *
          (weightedMovingHeatEta eta c t (g.1 : ℝ → ℝ) x - g.1 x)‖ ≤ _
      apply norm_integral_le_of_norm_le (hg_int.abs.const_mul E)
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      simpa [E, mul_comm] using mul_le_mul_of_nonneg_left
        (weightedMovingHeatEta_sub_le_bucErrorBound ht hg x)
        (abs_nonneg (g.1 x))
    _ = E * ∫ x : ℝ, |g.1 x| := by rw [integral_const_mul]
    _ = weightedMovingHeatBUCErrorBound eta c C g t *
        ∫ x : ℝ, |g.1 x| := rfl
/-- Squared `L²` error bound on the Lipschitz BUC core. -/
theorem weightedMovingHeatL2Semigroup_norm_sub_sq_le_of_bucRep
    {eta c t : ℝ} (ht : 0 < t) {C : NNReal}
    (Z : WholeLineRealL2) (g : WholeLineBUC)
    (hrep : (Z : ℝ → ℝ) =ᵐ[volume] (g.1 : ℝ → ℝ))
    (hg : LipschitzWith C (g.1 : ℝ → ℝ))
    (hg_int : Integrable (g.1 : ℝ → ℝ)) :
    ‖weightedMovingHeatL2Semigroup eta c t Z - Z‖ ^ 2 ≤
      (weightedMovingHeatGrowth eta c t ^ 2 - 1) * ‖Z‖ ^ 2 +
        2 * weightedMovingHeatBUCErrorBound eta c C g t *
          ∫ x : ℝ, |g.1 x| := by
  let S : WholeLineRealL2 := weightedMovingHeatL2Semigroup eta c t Z
  let a : ℝ := weightedMovingHeatGrowth eta c t
  let E : ℝ := weightedMovingHeatBUCErrorBound eta c C g t
  let I : ℝ := ∫ x : ℝ, |g.1 x|
  have ha : 0 ≤ a := by
    dsimp [a, weightedMovingHeatGrowth]
    positivity
  have hSnorm : ‖S‖ ≤ a * ‖Z‖ := by
    calc
      ‖S‖ ≤ ‖weightedMovingHeatL2Semigroup eta c t‖ * ‖Z‖ :=
        (weightedMovingHeatL2Semigroup eta c t).le_opNorm Z
      _ ≤ a * ‖Z‖ := mul_le_mul_of_nonneg_right
        (weightedMovingHeatL2Semigroup_norm_le_of_pos ht) (norm_nonneg _)
  have hSsq : ‖S‖ ^ 2 ≤ (a * ‖Z‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).2 hSnorm
  have hpairAbs : |⟪S, Z⟫ - ‖Z‖ ^ 2| ≤ E * I := by
    simpa [S, E, I] using
      weightedMovingHeatL2Semigroup_inner_error_le_of_bucRep
        ht Z g hrep hg hg_int
  have hpair : ‖Z‖ ^ 2 - E * I ≤ ⟪S, Z⟫ := by
    have := neg_le_of_abs_le hpairAbs
    linarith
  change ‖S - Z‖ ^ 2 ≤ (a ^ 2 - 1) * ‖Z‖ ^ 2 + 2 * E * I
  rw [norm_sub_sq_real]
  nlinarith
/-- Strong continuity at zero on the integrable Lipschitz BUC core. -/
theorem weightedMovingHeatL2Semigroup_tendsto_zero_of_bucRep
    {eta c : ℝ} {C : NNReal}
    (Z : WholeLineRealL2) (g : WholeLineBUC)
    (hrep : (Z : ℝ → ℝ) =ᵐ[volume] (g.1 : ℝ → ℝ))
    (hg : LipschitzWith C (g.1 : ℝ → ℝ))
    (hg_int : Integrable (g.1 : ℝ → ℝ)) :
    Tendsto (fun t : ℝ => weightedMovingHeatL2Semigroup eta c t Z)
      (nhdsWithin 0 (Ioi 0)) (nhds Z) := by
  let I : ℝ := ∫ x : ℝ, |g.1 x|
  let R : ℝ → ℝ := fun t =>
    (weightedMovingHeatGrowth eta c t ^ 2 - 1) * ‖Z‖ ^ 2 +
      2 * weightedMovingHeatBUCErrorBound eta c C g t * I
  have hgrowth : Tendsto (weightedMovingHeatGrowth eta c)
      (nhds 0) (nhds 1) := by
    have hcont : ContinuousAt (weightedMovingHeatGrowth eta c) 0 := by
      unfold weightedMovingHeatGrowth
      fun_prop
    simpa [weightedMovingHeatGrowth] using hcont.tendsto
  have hE := weightedMovingHeatBUCErrorBound_tendsto_zero eta c C g
  have hRfull : Tendsto R (nhds 0) (nhds 0) := by
    have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) (nhds 0) (nhds 1) :=
      tendsto_const_nhds
    have hfirst := ((hgrowth.pow 2).sub hone).mul_const (‖Z‖ ^ 2)
    have hsecond := (hE.const_mul 2).mul_const I
    simpa [R] using hfirst.add hsecond
  have hR : Tendsto R (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    hRfull.mono_left inf_le_left
  have hsq : Tendsto
      (fun t : ℝ =>
        ‖weightedMovingHeatL2Semigroup eta c t Z - Z‖ ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    apply squeeze_zero'
    · exact Eventually.of_forall fun _ => sq_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact weightedMovingHeatL2Semigroup_norm_sub_sq_le_of_bucRep
        ht Z g hrep hg hg_int
    · exact hR
  have hnorm : Tendsto
      (fun t : ℝ => ‖weightedMovingHeatL2Semigroup eta c t Z - Z‖)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hsqrt := hsq.sqrt
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg] using hsqrt
  apply tendsto_iff_dist_tendsto_zero.2
  simpa [dist_eq_norm] using hnorm
/-- Strong continuity at zero for an `L²` class with a smooth
compactly-supported representative. -/
theorem weightedMovingHeatL2Semigroup_tendsto_zero_of_smoothCompactRep
    {eta c : ℝ} (Z : WholeLineRealL2) {g : ℝ → ℝ}
    (hrep : (Z : ℝ → ℝ) =ᵐ[volume] g)
    (hcompact : HasCompactSupport g) (hsmooth : ContDiff ℝ ∞ g) :
    Tendsto (fun t : ℝ => weightedMovingHeatL2Semigroup eta c t Z)
      (nhdsWithin 0 (Ioi 0)) (nhds Z) := by
  obtain ⟨C, hC⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hcompact hsmooth (by simp)
  obtain ⟨M, hM⟩ :=
    hsmooth.continuous.bounded_above_of_compact_support hcompact
  let gBUC : WholeLineBUC := wholeLineBUCOfUniformBound g
    hC.uniformContinuous M (fun x => by
      simpa [Real.norm_eq_abs] using hM x)
  have hrepBUC : (Z : ℝ → ℝ) =ᵐ[volume] (gBUC.1 : ℝ → ℝ) := by
    exact hrep
  have hgBUC : LipschitzWith C (gBUC.1 : ℝ → ℝ) := by
    exact hC
  have hgInt : Integrable (gBUC.1 : ℝ → ℝ) := by
    exact hsmooth.continuous.integrable_of_hasCompactSupport hcompact
  exact weightedMovingHeatL2Semigroup_tendsto_zero_of_bucRep
    Z gBUC hrepBUC hgBUC hgInt
/-- Strong continuity at time zero on all of whole-line `L²`.  The proof
extends the smooth compact-support core result using the locally uniform
operator bound. -/
theorem weightedMovingHeatL2Semigroup_tendsto_zero
    (eta c : ℝ) (Z : WholeLineRealL2) :
    Tendsto (fun t : ℝ => weightedMovingHeatL2Semigroup eta c t Z)
      (nhdsWithin 0 (Ioi 0)) (nhds Z) := by
  let M : ℝ := Real.exp |eta ^ 2 - c * eta|
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hgrowth_le : ∀ {t : ℝ}, 0 < t → t < 1 →
      weightedMovingHeatGrowth eta c t ≤ M := by
    intro t ht ht1
    unfold weightedMovingHeatGrowth
    dsimp [M]
    apply Real.exp_le_exp.mpr
    calc
      (eta ^ 2 - c * eta) * t ≤ |(eta ^ 2 - c * eta) * t| :=
        le_abs_self _
      _ = |eta ^ 2 - c * eta| * t := by rw [abs_mul, abs_of_pos ht]
      _ ≤ |eta ^ 2 - c * eta| * 1 :=
        mul_le_mul_of_nonneg_left ht1.le (abs_nonneg _)
      _ = |eta ^ 2 - c * eta| := mul_one _
  rw [Metric.tendsto_nhds]
  intro eps heps
  let delta : ℝ := eps / (4 * (M + 1))
  have hdelta : 0 < delta := by
    dsimp [delta]
    positivity
  have hdense := MeasureTheory.Lp.dense_hasCompactSupport_contDiff
    (F := ℝ) (E := ℝ) (μ := (volume : Measure ℝ)) (p := 2)
    (by norm_num)
  obtain ⟨G, hGmem, hZG⟩ := hdense.exists_dist_lt Z hdelta
  rcases hGmem with ⟨g, hGrep, hgCompact, hgSmooth⟩
  have hGtend :=
    weightedMovingHeatL2Semigroup_tendsto_zero_of_smoothCompactRep
      (eta := eta) (c := c) G hGrep hgCompact hgSmooth
  have hGevent : ∀ᶠ t in nhdsWithin 0 (Ioi 0),
      dist (weightedMovingHeatL2Semigroup eta c t G) G < eps / 2 :=
    (Metric.tendsto_nhds.1 hGtend) (eps / 2) (half_pos heps)
  have htlt : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Ioi 0), t < (1 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [self_mem_nhdsWithin, htlt, hGevent] with t ht ht1 hcore
  have hop : ‖weightedMovingHeatL2Semigroup eta c t‖ ≤ M :=
    (weightedMovingHeatL2Semigroup_norm_le_of_pos ht).trans
      (hgrowth_le ht ht1)
  have hmap : dist
      (weightedMovingHeatL2Semigroup eta c t Z)
      (weightedMovingHeatL2Semigroup eta c t G) ≤ M * dist Z G := by
    exact ((weightedMovingHeatL2Semigroup eta c t).dist_le_opNorm Z G).trans
      (mul_le_mul_of_nonneg_right hop dist_nonneg)
  have hdeltaEq : (M + 1) * delta = eps / 4 := by
    dsimp [delta]
    field_simp
  have htail : M * dist Z G + dist G Z < eps / 4 := by
    rw [dist_comm G Z]
    calc
      M * dist Z G + dist Z G = (M + 1) * dist Z G := by ring
      _ < (M + 1) * delta :=
        mul_lt_mul_of_pos_left hZG (add_pos_of_pos_of_nonneg hM zero_le_one)
      _ = eps / 4 := hdeltaEq
  calc
    dist (weightedMovingHeatL2Semigroup eta c t Z) Z ≤
        dist (weightedMovingHeatL2Semigroup eta c t Z)
            (weightedMovingHeatL2Semigroup eta c t G) +
          dist (weightedMovingHeatL2Semigroup eta c t G) G + dist G Z := by
      calc
        _ ≤ dist (weightedMovingHeatL2Semigroup eta c t Z)
              (weightedMovingHeatL2Semigroup eta c t G) +
            dist (weightedMovingHeatL2Semigroup eta c t G) Z :=
          dist_triangle _ _ _
        _ ≤ dist (weightedMovingHeatL2Semigroup eta c t Z)
              (weightedMovingHeatL2Semigroup eta c t G) +
            (dist (weightedMovingHeatL2Semigroup eta c t G) G +
              dist G Z) := add_le_add le_rfl (dist_triangle _ _ _)
        _ = _ := by ring
    _ ≤ M * dist Z G +
        dist (weightedMovingHeatL2Semigroup eta c t G) G + dist G Z := by
      gcongr
    _ < eps := by linarith
theorem WholeLineL2SchurKernelData.toCLM_norm_le
    {L : ℝ → ℝ → ℝ} {C : ℝ}
    (hK : WholeLineL2SchurKernelData L C) : ‖hK.toCLM‖ ≤ C := by
  exact LinearMap.mkContinuous_norm_le _ hK.mass_nonneg hK.toL2Fun_norm_le
theorem weightedMovingHeatGeneratorMass_le_bound
    {eta c t : ℝ} (ht : 0 < t) :
    weightedMovingHeatGeneratorMass eta c t ≤
      weightedMovingHeatGeneratorMassBound eta c t := by
  let H2 : ℝ → ℝ := fun z =>
    |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z|
  let H1 : ℝ → ℝ := fun z =>
    |deriv (fun w : ℝ => heatKernel t w) z|
  let H0 : ℝ → ℝ := fun z => heatKernel t z
  let G : ℝ → ℝ := fun z =>
    weightedMovingHeatGrowth eta c t *
      (H2 z + |c - 2 * eta| * H1 z +
        |eta ^ 2 - c * eta| * H0 z)
  have hGint : Integrable G volume := by
    have h2 :=
      Chemotaxis.IntervalNeumannFullKernel.secondDeriv_heatKernel_abs_integrable ht
    have h1 := heatKernel_deriv_abs_integrable ht
    have h0 := heatKernel_integrable ht
    dsimp only [G, H2, H1, H0]
    exact ((h2.add (h1.const_mul |c - 2 * eta|)).add
      (h0.const_mul |eta ^ 2 - c * eta|)).const_mul
        (weightedMovingHeatGrowth eta c t)
  have hbaseInt := weightedMovingHeatGeneratorBase_abs_integrable
    (eta := eta) (c := c) ht
  have hpoint : ∀ z,
      |weightedMovingHeatGeneratorBase eta c t z| ≤ G z := by
    intro z
    have hg : 0 ≤ weightedMovingHeatGrowth eta c t := Real.exp_nonneg _
    have hk : 0 ≤ heatKernel t z := heatKernel_nonneg ht z
    unfold weightedMovingHeatGeneratorBase
    rw [abs_mul, abs_of_nonneg hg]
    dsimp only [G, H2, H1, H0]
    apply mul_le_mul_of_nonneg_left _ hg
    calc
      |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z +
          (c - 2 * eta) * deriv (fun w : ℝ => heatKernel t w) z +
          (eta ^ 2 - c * eta) * heatKernel t z| ≤
          |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z| +
            |(c - 2 * eta) * deriv (fun w : ℝ => heatKernel t w) z| +
            |(eta ^ 2 - c * eta) * heatKernel t z| := by
        exact (abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)
      _ = |deriv (fun u : ℝ => deriv (fun w : ℝ => heatKernel t w) u) z| +
            |c - 2 * eta| * |deriv (fun w : ℝ => heatKernel t w) z| +
            |eta ^ 2 - c * eta| * heatKernel t z := by
        rw [abs_mul, abs_mul, abs_of_nonneg hk]
  have hmono : weightedMovingHeatGeneratorMass eta c t ≤ ∫ z : ℝ, G z := by
    unfold weightedMovingHeatGeneratorMass
    exact integral_mono hbaseInt hGint hpoint
  have h2int : Integrable H2 volume :=
    Chemotaxis.IntervalNeumannFullKernel.secondDeriv_heatKernel_abs_integrable ht
  have h1int : Integrable H1 volume := heatKernel_deriv_abs_integrable ht
  have h0int : Integrable H0 volume := heatKernel_integrable ht
  have hG_eval :
      (∫ z : ℝ, G z) = weightedMovingHeatGrowth eta c t *
        ((∫ z : ℝ, H2 z) +
          |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi * t)) +
          |eta ^ 2 - c * eta|) := by
    have hadd12 :
        (∫ z : ℝ, H2 z + |c - 2 * eta| * H1 z) =
          (∫ z : ℝ, H2 z) +
            ∫ z : ℝ, |c - 2 * eta| * H1 z :=
      integral_add h2int (h1int.const_mul |c - 2 * eta|)
    have hadd120 :
        (∫ z : ℝ,
            (H2 z + |c - 2 * eta| * H1 z) +
              |eta ^ 2 - c * eta| * H0 z) =
          (∫ z : ℝ, H2 z + |c - 2 * eta| * H1 z) +
            ∫ z : ℝ, |eta ^ 2 - c * eta| * H0 z :=
      integral_add (h2int.add (h1int.const_mul |c - 2 * eta|))
        (h0int.const_mul |eta ^ 2 - c * eta|)
    dsimp only [G]
    rw [integral_const_mul]
    rw [hadd120, hadd12]
    rw [integral_const_mul, integral_const_mul,
      heatKernel_deriv_abs_integral ht,
      heatKernel_integral_eq_one ht, mul_one]
  rw [hG_eval] at hmono
  unfold weightedMovingHeatGeneratorMassBound
  refine hmono.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  have h2bound :=
    Chemotaxis.IntervalNeumannFullKernel.secondDeriv_heatKernel_abs_integral_le ht
  linarith
theorem weightedMovingHeatGeneratorL2CLM_norm_le
    {eta c t : ℝ} (ht : 0 < t) :
    ‖weightedMovingHeatGeneratorL2CLM eta c t ht‖ ≤
      weightedMovingHeatGeneratorMass eta c t :=
  (weightedMovingHeatGeneratorSchurData eta c t ht).toCLM_norm_le
/-- On `(0,h]`, the inverse square-root singularity is dominated by the
inverse-time singularity with coefficient `sqrt h`. -/
theorem rpow_neg_half_le_sqrt_mul_rpow_neg_one
    {r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    r ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt h * r ^ (-(1 : ℝ)) := by
  have hr0 : 0 ≤ r := hr.le
  have hh0 : 0 ≤ h := hr.le.trans hrh
  have hsqrt : Real.sqrt r ≤ Real.sqrt h := Real.sqrt_le_sqrt hrh
  have hinv0 : 0 ≤ r ^ (-(1 : ℝ)) := Real.rpow_nonneg hr0 _
  have hfactor :
      r ^ (-(1 / 2 : ℝ)) =
        Real.sqrt r * r ^ (-(1 : ℝ)) := by
    calc
      r ^ (-(1 / 2 : ℝ)) =
          r ^ ((1 / 2 : ℝ) + (-(1 : ℝ))) := by congr 1; ring
      _ = r ^ (1 / 2 : ℝ) * r ^ (-(1 : ℝ)) := by
        rw [Real.rpow_add hr]
      _ = Real.sqrt r * r ^ (-(1 : ℝ)) := by
        rw [Real.sqrt_eq_rpow]
  rw [hfactor]
  exact mul_le_mul_of_nonneg_right hsqrt hinv0
/-- On `(0,h]`, a constant is dominated by `h / r`. -/
theorem one_le_mul_rpow_neg_one
    {r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    1 ≤ h * r ^ (-(1 : ℝ)) := by
  rw [Real.rpow_neg_one]
  exact (le_div_iff₀ hr).2 (by simpa using hrh)
theorem weightedMovingHeatGeneratorHorizonConst_nonneg
    {eta c h : ℝ} (hh : 0 ≤ h) :
    0 ≤ weightedMovingHeatGeneratorHorizonConst eta c h := by
  unfold weightedMovingHeatGeneratorHorizonConst
  positivity
/-- The explicit generator mass majorant has the native analytic-semigroup
`r⁻¹` bound on every finite window `(0,h]`. -/
theorem weightedMovingHeatGeneratorMassBound_le_horizon
    {eta c r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    weightedMovingHeatGeneratorMassBound eta c r ≤
      weightedMovingHeatGeneratorHorizonConst eta c h *
        r ^ (-(1 : ℝ)) := by
  have hr0 : 0 ≤ r := hr.le
  have hh0 : 0 ≤ h := hr.le.trans hrh
  have hlambda :
      (eta ^ 2 - c * eta) * r ≤ |eta ^ 2 - c * eta| * h := by
    calc
      (eta ^ 2 - c * eta) * r ≤ |eta ^ 2 - c * eta| * r :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hr0
      _ ≤ |eta ^ 2 - c * eta| * h :=
        mul_le_mul_of_nonneg_left hrh (abs_nonneg _)
  have hgrowth :
      weightedMovingHeatGrowth eta c r ≤
        Real.exp (|eta ^ 2 - c * eta| * h) := by
    unfold weightedMovingHeatGrowth
    exact Real.exp_le_exp.mpr hlambda
  have hhalf := rpow_neg_half_le_sqrt_mul_rpow_neg_one hr hrh
  have hone := one_le_mul_rpow_neg_one hr hrh
  have hgradCoeff :
      0 ≤ |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) := by
    positivity
  have hzeroCoeff : 0 ≤ |eta ^ 2 - c * eta| := abs_nonneg _
  have hgrad := mul_le_mul_of_nonneg_left hhalf hgradCoeff
  have hgrad' :
      |c - 2 * eta| *
          ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) ≤
        (|c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi))) *
          (Real.sqrt h * r ^ (-(1 : ℝ))) := by
    simpa only [mul_assoc] using hgrad
  have hzero := mul_le_mul_of_nonneg_left hone hzeroCoeff
  have hzero' :
      |eta ^ 2 - c * eta| ≤
        |eta ^ 2 - c * eta| * (h * r ^ (-(1 : ℝ))) := by
    simpa only [mul_one] using hzero
  have hbracket :
      (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
          |c - 2 * eta| *
            ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
          |eta ^ 2 - c * eta| ≤
        ((5 * Real.sqrt 2 / 2) +
            |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) * Real.sqrt h +
            |eta ^ 2 - c * eta| * h) * r ^ (-(1 : ℝ)) := by
    calc
      (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            |c - 2 * eta| *
              ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
            |eta ^ 2 - c * eta| ≤
          (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            (|c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi))) *
              (Real.sqrt h * r ^ (-(1 : ℝ))) +
            |eta ^ 2 - c * eta| *
              (h * r ^ (-(1 : ℝ))) := by
        exact add_le_add (add_le_add le_rfl hgrad') hzero'
      _ = ((5 * Real.sqrt 2 / 2) +
            |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) * Real.sqrt h +
            |eta ^ 2 - c * eta| * h) * r ^ (-(1 : ℝ)) := by ring
  have hraw0 :
      0 ≤ (5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
          |c - 2 * eta| *
            ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
          |eta ^ 2 - c * eta| := by
    positivity
  unfold weightedMovingHeatGeneratorMassBound
  rw [two_div_sqrt_four_pi_mul_eq_rpow_cauchy hr]
  calc
    weightedMovingHeatGrowth eta c r *
          ((5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            |c - 2 * eta| *
              ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
            |eta ^ 2 - c * eta|) ≤
        Real.exp (|eta ^ 2 - c * eta| * h) *
          ((5 * Real.sqrt 2 / 2) * r ^ (-(1 : ℝ)) +
            |c - 2 * eta| *
              ((2 / Real.sqrt (4 * Real.pi)) * r ^ (-(1 / 2 : ℝ))) +
            |eta ^ 2 - c * eta|) :=
      mul_le_mul_of_nonneg_right hgrowth hraw0
    _ ≤ Real.exp (|eta ^ 2 - c * eta| * h) *
          (((5 * Real.sqrt 2 / 2) +
              |c - 2 * eta| * (2 / Real.sqrt (4 * Real.pi)) * Real.sqrt h +
              |eta ^ 2 - c * eta| * h) * r ^ (-(1 : ℝ))) :=
      mul_le_mul_of_nonneg_left hbracket (Real.exp_nonneg _)
    _ = weightedMovingHeatGeneratorHorizonConst eta c h *
          r ^ (-(1 : ℝ)) := by
      unfold weightedMovingHeatGeneratorHorizonConst
      ring
/-- Native `r⁻¹` operator-norm input for the abstract generator-cancellation
lemma, now discharged by the concrete conjugated Gaussian kernel. -/
theorem weightedMovingHeatGeneratorL2CLM_norm_le_horizon
    {eta c r h : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    ‖weightedMovingHeatGeneratorL2CLM eta c r hr‖ ≤
      weightedMovingHeatGeneratorHorizonConst eta c h *
        r ^ (-(1 : ℝ)) := by
  exact (weightedMovingHeatGeneratorL2CLM_norm_le hr).trans
    ((weightedMovingHeatGeneratorMass_le_bound hr).trans
      (weightedMovingHeatGeneratorMassBound_le_horizon hr hrh))
/-- The concrete representative of the generator-smoothed `L²` class is the
signed Gaussian generator convolution. -/
theorem weightedMovingHeatGeneratorL2CLM_coe_ae
    {eta c r : ℝ} (hr : 0 < r) (Z : WholeLineRealL2) :
    (((weightedMovingHeatGeneratorL2CLM eta c r hr) Z :
        WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun x => ∫ y : ℝ,
        weightedMovingHeatGeneratorKernel eta c r x y * Z y := by
  exact (weightedMovingHeatGeneratorSchurData eta c r hr).toL2Fun_coe_ae Z
theorem weightedMovingHeatL2Generator_of_pos
    {eta c r : ℝ} (hr : 0 < r) :
    weightedMovingHeatL2Generator eta c r =
      weightedMovingHeatGeneratorL2CLM eta c r hr := by
  simp only [weightedMovingHeatL2Generator, dif_pos hr]
/-- Directly packaged `hA` input for
`generator_holder_remainder_pointwise` and its integral corollaries. -/
theorem weightedMovingHeatL2Generator_norm_le_horizon
    (eta c h : ℝ) :
    ∀ r ∈ Ioc (0 : ℝ) h,
      ‖weightedMovingHeatL2Generator eta c r‖ ≤
        weightedMovingHeatGeneratorHorizonConst eta c h *
          r ^ (-(1 : ℝ)) := by
  intro r hr
  rw [weightedMovingHeatL2Generator_of_pos hr.1]
  exact weightedMovingHeatGeneratorL2CLM_norm_le_horizon hr.1 hr.2
/-- Absolute integrability of the generator/heat double kernel against an
arbitrary `L²` datum. -/
theorem weightedMovingHeatGeneratorKernel_comp_integrable
    {eta c r q x : ℝ} (hr : 0 < r) (hq : 0 < q)
    (Z : WholeLineRealL2) :
    Integrable
      (fun p : ℝ × ℝ =>
        weightedMovingHeatGeneratorKernel eta c r x p.1 *
          weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2)
      (volume.prod volume) := by
  let J : ℝ × ℝ → ℝ := fun p =>
    weightedMovingHeatGeneratorKernel eta c r x p.1 *
      weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2
  let K : ℝ :=
    (∫ z : ℝ,
        weightedMovingHeatMarkovKernel eta c q (0 : ℝ) z ^ (2 : ℝ)) ^
          (1 / (2 : ℝ)) *
      (∫ z : ℝ, Z z ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
  have hJmeas : AEStronglyMeasurable J (volume.prod volume) := by
    apply Measurable.aestronglyMeasurable
    dsimp [J]
    exact (((weightedMovingHeatGeneratorKernel_measurable
      (eta := eta) (c := c) hr).comp
        (measurable_const.prodMk measurable_fst)).mul
      ((weightedMovingHeatMarkovKernel_measurable eta c q).comp
        (measurable_fst.prodMk measurable_snd))).mul
      ((Lp.stronglyMeasurable Z).measurable.comp measurable_snd)
  have hsections : ∀ y : ℝ, Integrable (fun z : ℝ => J (y, z)) := by
    intro y
    have hraw := (weightedMovingHeatMarkovKernel_mul_integrable
      (eta := eta) (c := c) hq y Z).const_mul
        (weightedMovingHeatGeneratorKernel eta c r x y)
    simpa [J, mul_assoc] using hraw
  have hrowSq : ∀ y : ℝ,
      (∫ z : ℝ,
          weightedMovingHeatMarkovKernel eta c q y z ^ (2 : ℝ)) =
        ∫ z : ℝ,
          weightedMovingHeatMarkovKernel eta c q (0 : ℝ) z ^ (2 : ℝ) := by
    intro y
    unfold weightedMovingHeatMarkovKernel
    have hshift (a : ℝ) :
        (∫ z : ℝ, heatKernel q (a - z) ^ (2 : ℝ)) =
          ∫ z : ℝ, heatKernel q z ^ (2 : ℝ) := by
      calc
        (∫ z : ℝ, heatKernel q (a - z) ^ (2 : ℝ)) =
            ∫ z : ℝ, (fun w : ℝ => heatKernel q w ^ (2 : ℝ))
              (z + (-a)) := by
                apply integral_congr_ae
                filter_upwards with z
                rw [← heatKernel_neg]
                congr 3
                ring
        _ = ∫ z : ℝ, heatKernel q z ^ (2 : ℝ) :=
          MeasureTheory.integral_add_right_eq_self
            (μ := (volume : Measure ℝ))
            (fun w : ℝ => heatKernel q w ^ (2 : ℝ)) (-a)
    rw [hshift (y + (c - 2 * eta) * q)]
    simpa only [zero_add] using (hshift ((c - 2 * eta) * q)).symm
  have hholder : ∀ y : ℝ,
      ∫ z : ℝ, ‖weightedMovingHeatMarkovKernel eta c q y z‖ * ‖Z z‖ ≤ K := by
    intro y
    have hheat : MemLp (weightedMovingHeatMarkovKernel eta c q y)
        (ENNReal.ofReal (2 : ℝ)) volume := by
      simpa using weightedMovingHeatMarkovKernel_memLp_two
        (eta := eta) (c := c) hq y
    have hZ : MemLp (Z : ℝ → ℝ) (ENNReal.ofReal (2 : ℝ)) volume := by
      simpa using Lp.memLp Z
    have hraw := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
      (p := (2 : ℝ)) (q := (2 : ℝ)) (μ := volume)
      (f := weightedMovingHeatMarkovKernel eta c q y) (g := (Z : ℝ → ℝ))
      Real.HolderConjugate.two_two hheat hZ
    calc
      ∫ z : ℝ, ‖weightedMovingHeatMarkovKernel eta c q y z‖ * ‖Z z‖ ≤
          (∫ z : ℝ,
              weightedMovingHeatMarkovKernel eta c q y z ^ (2 : ℝ)) ^
                (1 / (2 : ℝ)) *
            (∫ z : ℝ, Z z ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hraw
      _ = K := by rw [hrowSq y]
  have hsecMeas : AEStronglyMeasurable
      (fun y : ℝ => ∫ z : ℝ, ‖J (y, z)‖) volume :=
    hJmeas.norm.integral_prod_right'
  have hmajorInt : Integrable
      (fun y : ℝ => K *
        |weightedMovingHeatGeneratorKernel eta c r x y|) volume :=
    (weightedMovingHeatGeneratorKernel_abs_row_integrable
      (eta := eta) (c := c) hr x).const_mul K
  have hsecBound : ∀ y : ℝ,
      (∫ z : ℝ, ‖J (y, z)‖) ≤
        K * |weightedMovingHeatGeneratorKernel eta c r x y| := by
    intro y
    rw [show (∫ z : ℝ, ‖J (y, z)‖) =
        |weightedMovingHeatGeneratorKernel eta c r x y| *
          ∫ z : ℝ,
            ‖weightedMovingHeatMarkovKernel eta c q y z‖ * ‖Z z‖ by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      dsimp [J]
      simp only [abs_mul]
      ring]
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left (hholder y) (abs_nonneg _)
  exact (integrable_prod_iff hJmeas).2
    ⟨Eventually.of_forall hsections,
      hmajorInt.mono' hsecMeas (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact hsecBound y)⟩
/-- The positive-time generator commutes through a later heat step.  This is
the concrete `L²` version of `A(r) S(q) = A(r+q)`. -/
theorem weightedMovingHeatGeneratorL2CLM_comp_heat
    {eta c r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    (weightedMovingHeatGeneratorL2CLM eta c r hr).comp
        (weightedMovingHeatL2CLM eta c q hq) =
      weightedMovingHeatGeneratorL2CLM eta c (r + q) (add_pos hr hq) := by
  ext Z
  simp only [ContinuousLinearMap.comp_apply, weightedMovingHeatL2CLM_apply]
  have houter := weightedMovingHeatGeneratorL2CLM_coe_ae
    (eta := eta) (c := c) hr (weightedMovingHeatL2Fun eta c q hq Z)
  have hinner := weightedMovingHeatL2Fun_coe_ae
    (eta := eta) (c := c) hq Z
  have hright := weightedMovingHeatGeneratorL2CLM_coe_ae
    (eta := eta) (c := c) (add_pos hr hq) Z
  filter_upwards [houter, hright] with x hxOuter hxRight
  rw [hxOuter, hxRight]
  have hreplace :
      (∫ y : ℝ,
          weightedMovingHeatGeneratorKernel eta c r x y *
            (((weightedMovingHeatL2Fun eta c q hq Z : WholeLineRealL2) :
              ℝ → ℝ) y)) =
        ∫ y : ℝ,
          weightedMovingHeatGeneratorKernel eta c r x y *
            weightedMovingHeatEta eta c q (Z : ℝ → ℝ) y := by
    apply integral_congr_ae
    filter_upwards [hinner] with y hy
    rw [hy]
  rw [hreplace]
  unfold weightedMovingHeatEta
  let J : ℝ × ℝ → ℝ := fun p =>
    weightedMovingHeatGeneratorKernel eta c r x p.1 *
      weightedMovingHeatMarkovKernel eta c q p.1 p.2 * Z p.2
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun y z : ℝ => J (y, z))
    (weightedMovingHeatGeneratorKernel_comp_integrable
      (eta := eta) (c := c) (x := x) hr hq Z)
  rw [show
      (∫ y : ℝ,
          weightedMovingHeatGeneratorKernel eta c r x y *
            (weightedMovingHeatGrowth eta c q *
              ∫ z : ℝ,
                weightedMovingHeatMarkovKernel eta c q y z * Z z)) =
        weightedMovingHeatGrowth eta c q *
          ∫ y : ℝ, ∫ z : ℝ, J (y, z) by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [show
        (∫ z : ℝ, J (y, z)) =
          weightedMovingHeatGeneratorKernel eta c r x y *
            ∫ z : ℝ,
              weightedMovingHeatMarkovKernel eta c q y z * Z z by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      dsimp [J]
      ring]
    ring]
  rw [hswap]
  rw [show
      weightedMovingHeatGrowth eta c q *
          (∫ z : ℝ, ∫ y : ℝ, J (y, z)) =
        ∫ z : ℝ,
          weightedMovingHeatGeneratorKernel eta c (r + q) x z * Z z by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    dsimp [J]
    rw [integral_mul_const, ← mul_assoc,
      weightedMovingHeatGeneratorKernel_convolution_add hr hq]]
/-- Totalized generator-shift law at nonnegative later times. -/
theorem weightedMovingHeatL2Generator_comp_semigroup_add
    {eta c r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) :
    (weightedMovingHeatL2Generator eta c r).comp
        (weightedMovingHeatL2Semigroup eta c q) =
      weightedMovingHeatL2Generator eta c (r + q) := by
  rcases hq.eq_or_lt with hq0 | hq
  · subst q
    rw [weightedMovingHeatL2Semigroup_zero, add_zero]
    ext Z
    rfl
  · rw [weightedMovingHeatL2Generator_of_pos hr,
      weightedMovingHeatL2Semigroup_of_pos hq,
      weightedMovingHeatL2Generator_of_pos (add_pos hr hq)]
    exact weightedMovingHeatGeneratorL2CLM_comp_heat hr hq
/-- Pointwise positive-time derivative of the full weighted moving heat
kernel. -/
theorem weightedMovingHeatFullKernel_hasDerivAt
    {eta c t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun s => weightedMovingHeatFullKernel eta c s z)
      (weightedMovingHeatGeneratorBase eta c t
        (z + (c - 2 * eta) * t)) t := by
  let d : ℝ := c - 2 * eta
  let lam : ℝ := eta ^ 2 - c * eta
  let w : ℝ → ℝ := fun s => z + d * s
  let coeff : ℝ → ℝ := fun s => 1 / Real.sqrt (4 * Real.pi * s)
  let arg : ℝ → ℝ := fun s => -(w s) ^ 2 / (4 * s)
  have hw : HasDerivAt w d t := by
    dsimp [w]
    refine ((hasDerivAt_const t z).add ((hasDerivAt_id t).const_mul d)).congr_deriv ?_
    ring
  have hlin : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) t := by
    refine ((hasDerivAt_id t).const_mul (4 * Real.pi)).congr_deriv ?_
    ring
  have hlin0 : 4 * Real.pi * t ≠ 0 := by positivity
  have hsqrt := hlin.sqrt hlin0
  have hsqrt0 : Real.sqrt (4 * Real.pi * t) ≠ 0 := by positivity
  have hcoeff0 := (hasDerivAt_const t (1 : ℝ)).div hsqrt hsqrt0
  have hcoeff : HasDerivAt coeff
      (-(1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t))) t := by
    dsimp [coeff]
    refine hcoeff0.congr_deriv ?_
    have hsquare : Real.sqrt (4 * Real.pi * t) ^ 2 = 4 * Real.pi * t :=
      Real.sq_sqrt (by positivity)
    have hsquare' : Real.sqrt (t * 4 * Real.pi) ^ 2 = 4 * Real.pi * t := by
      rw [show t * 4 * Real.pi = 4 * Real.pi * t by ring]
      exact hsquare
    rw [hsquare]
    field_simp
    ring
  have hnum := (hw.pow 2).neg
  have hden : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
    refine ((hasDerivAt_id t).const_mul 4).congr_deriv ?_
    ring
  have ht4 : 4 * t ≠ 0 := by positivity
  have harg0 := hnum.div hden ht4
  have harg : HasDerivAt arg
      ((w t) ^ 2 / (4 * t ^ 2) - d * (w t) / (2 * t)) t := by
    dsimp [arg]
    refine harg0.congr_deriv ?_
    dsimp [w]
    norm_num
    field_simp [ne_of_gt ht]
    ring
  have hheat0 := hcoeff.mul harg.exp
  have hheat1 := hheat0.congr_of_eventuallyEq (show
      (fun s => heatKernel s (w s)) =ᶠ[nhds t]
        coeff * fun s => Real.exp (arg s) by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rfl)
  have hheat : HasDerivAt (fun s => heatKernel s (w s))
      (heatKernel t (w t) *
        ((w t) ^ 2 / (4 * t ^ 2) - 1 / (2 * t) - d * (w t) / (2 * t))) t := by
    apply hheat1.congr_deriv
    unfold heatKernel
    dsimp [coeff, arg]
    field_simp [ne_of_gt ht]
    ring
  have hgrowth : HasDerivAt (fun s : ℝ => Real.exp (lam * s))
      (lam * Real.exp (lam * t)) t := by
    simpa [Function.comp_def, mul_comm] using
      ((hasDerivAt_id t).const_mul lam).exp
  have hprod := hgrowth.mul hheat
  dsimp [weightedMovingHeatFullKernel, weightedMovingHeatGeneratorBase,
    weightedMovingHeatGrowth]
  apply hprod.congr_deriv
  dsimp [lam, d, w] at hprod ⊢
  rw [Chemotaxis.IntervalNeumannFullKernel.deriv_deriv_heatKernel ht]
  rw [deriv_heatKernel ht]
  field_simp [ne_of_gt ht]
  ring
/-- The scalar full-kernel difference quotients converge to the generator in
`L¹(ℝ)`. -/
theorem weightedMovingHeatFullKernel_slope_error_L1_tendsto_zero
    {eta c t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun s : ℝ => ∫ z : ℝ,
        |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s -
          weightedMovingHeatGeneratorBase eta c t
            (z + (c - 2 * eta) * t)|)
      (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
  rcases weightedMovingHeatFullGenerator_local_integrable_bound
      (eta := eta) (c := c) ht with ⟨C, hC, hbaseInt, hgenBound⟩
  let G : ℝ → ℝ := fun z =>
    weightedMovingHeatGeneratorBase eta c t
      (z + (c - 2 * eta) * t)
  let base : ℝ → ℝ := fun z =>
    C * Real.exp (-(1 / (24 * t)) * z ^ 2)
  let bound : ℝ → ℝ := fun z => 2 * base z
  let F : ℝ → ℝ → ℝ := fun s z =>
    |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s - G z|
  have htball : t ∈ Metric.ball t (t / 2) :=
    Metric.mem_ball_self (half_pos ht)
  have hFmeas : ∀ᶠ s in nhdsWithin t ({t}ᶜ),
      AEStronglyMeasurable (F s) volume := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.ball_mem_nhds t (half_pos ht))] with s hs
    have hdist := Metric.mem_ball.mp hs
    rw [Real.dist_eq] at hdist
    have hspos : 0 < s := by linarith [(abs_lt.mp hdist).1]
    have hBs : Continuous (weightedMovingHeatFullKernel eta c s) := by
      unfold weightedMovingHeatFullKernel weightedMovingHeatGrowth heatKernel
      fun_prop
    have hBt : Continuous (weightedMovingHeatFullKernel eta c t) := by
      unfold weightedMovingHeatFullKernel weightedMovingHeatGrowth heatKernel
      fun_prop
    have hG : Continuous G := by
      dsimp [G]
      exact (weightedMovingHeatGeneratorBase_continuous
        (eta := eta) (c := c) ht).comp
          (continuous_id.add continuous_const)
    dsimp [F]
    simp only [slope_def_module, smul_eq_mul]
    exact ((continuous_const.mul (hBs.sub hBt)).sub hG).abs.aestronglyMeasurable
  have hboundEventually : ∀ᶠ s in nhdsWithin t ({t}ᶜ),
      ∀ᵐ z ∂volume, ‖F s z‖ ≤ bound z := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Metric.ball_mem_nhds t (half_pos ht)),
      self_mem_nhdsWithin] with s hs hsne
    have hst : s ≠ t := by simpa using hsne
    filter_upwards with z
    have hderiv : ∀ q ∈ Metric.ball t (t / 2),
        HasDerivWithinAt
          (fun a => weightedMovingHeatFullKernel eta c a z)
          (weightedMovingHeatGeneratorBase eta c q
            (z + (c - 2 * eta) * q))
          (Metric.ball t (t / 2)) q := by
      intro q hq
      have hdist := Metric.mem_ball.mp hq
      rw [Real.dist_eq] at hdist
      have hqpos : 0 < q := by linarith [(abs_lt.mp hdist).1]
      exact (weightedMovingHeatFullKernel_hasDerivAt
        (eta := eta) (c := c) hqpos z).hasDerivWithinAt
    have hmvt := (convex_ball t (t / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun a => weightedMovingHeatFullKernel eta c a z)
      (f' := fun q => weightedMovingHeatGeneratorBase eta c q
        (z + (c - 2 * eta) * q))
      (C := base z) hderiv
      (fun q hq => by
        rw [Real.norm_eq_abs]
        exact hgenBound q hq z)
      htball hs
    have hslope :
        ‖slope (fun q => weightedMovingHeatFullKernel eta c q z) t s‖ ≤
          base z := by
      have hapos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
      rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv,
        inv_mul_le_iff₀ hapos]
      simpa only [Real.norm_eq_abs, mul_comm] using hmvt
    have hGz : |G z| ≤ base z := by
      dsimp [G, base]
      exact hgenBound t htball z
    dsimp [F, bound]
    rw [abs_abs]
    calc
      |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s - G z| ≤
          |slope (fun q => weightedMovingHeatFullKernel eta c q z) t s| +
            |G z| := abs_sub _ _
      _ ≤ base z + base z := by
        exact add_le_add (by simpa only [Real.norm_eq_abs] using hslope) hGz
      _ = 2 * base z := by ring
  have hboundInt : Integrable bound volume := by
    dsimp [bound, base]
    exact hbaseInt.const_mul 2
  have hlim : ∀ᵐ z ∂volume,
      Tendsto (fun s => F s z) (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
    filter_upwards with z
    have hslope := (weightedMovingHeatFullKernel_hasDerivAt
      (eta := eta) (c := c) ht z).tendsto_slope
    have hsub := hslope.sub_const
      (weightedMovingHeatGeneratorBase eta c t
        (z + (c - 2 * eta) * t))
    have habs := hsub.abs
    simpa only [F, G, sub_self, abs_zero] using habs
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := nhdsWithin t ({t}ᶜ))
    (F := F) (f := fun _ : ℝ => (0 : ℝ))
    bound hFmeas hboundEventually hboundInt hlim
  simpa only [F, G, integral_zero] using hDCT
/-- At every positive time, the totalized weighted moving heat family is
differentiable in operator norm and its derivative is the concrete Gaussian
generator. -/
theorem weightedMovingHeatL2Semigroup_hasDerivAt
    {eta c t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ => weightedMovingHeatL2Semigroup eta c s)
      (weightedMovingHeatL2Generator eta c t) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hmass : Tendsto
      (weightedMovingHeatFullKernelSlopeErrorMass eta c t)
      (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
    exact (weightedMovingHeatFullKernel_slope_error_L1_tendsto_zero
              (eta := eta) (c := c) ht)
  have hupper : ∀ᶠ s in nhdsWithin t ({t}ᶜ),
      ‖slope (fun q : ℝ => weightedMovingHeatL2Semigroup eta c q) t s -
          weightedMovingHeatL2Generator eta c t‖ ≤
        weightedMovingHeatFullKernelSlopeErrorMass eta c t s := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.ball_mem_nhds t (half_pos ht))] with s hsball
    have hdist := Metric.mem_ball.mp hsball
    rw [Real.dist_eq] at hdist
    have hs : 0 < s := by
      linarith [(abs_lt.mp hdist).1]
    let hE := weightedMovingHeatSlopeErrorSchurData eta c t s ht hs
    have hEq :
        slope (fun q : ℝ => weightedMovingHeatL2Semigroup eta c q) t s -
            weightedMovingHeatL2Generator eta c t = hE.toCLM := by
      simp only [slope_def_module]
      rw [weightedMovingHeatL2Semigroup_of_pos hs,
        weightedMovingHeatL2Semigroup_of_pos ht,
        weightedMovingHeatL2Generator_of_pos ht]
      exact (weightedMovingHeatSlopeErrorSchurData_toCLM_eq ht hs).symm
    rw [hEq]
    exact hE.toCLM_norm_le
  have herr : Tendsto
      (fun s : ℝ =>
        slope (fun q : ℝ => weightedMovingHeatL2Semigroup eta c q) t s -
          weightedMovingHeatL2Generator eta c t)
      (nhdsWithin t ({t}ᶜ)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _)
      hupper hmass
  simpa only [sub_add_cancel, zero_add] using
    herr.add_const (weightedMovingHeatL2Generator eta c t)
/-- Evaluation of the operator-norm derivative gives the positive-time
generator law for every whole-line `L²` datum. -/
theorem weightedMovingHeatL2Semigroup_orbit_hasDerivAt
    {eta c t : ℝ} (ht : 0 < t) (Z : WholeLineRealL2) :
    HasDerivAt
      (fun s : ℝ => weightedMovingHeatL2Semigroup eta c s Z)
      (weightedMovingHeatL2Generator eta c t Z) t := by
  simpa using
    (weightedMovingHeatL2Semigroup_hasDerivAt
      (eta := eta) (c := c) ht).clm_apply (hasDerivAt_const t Z)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Topology
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- On every square-integrable measurable field, the total lift is the
canonical lift and hence realizes the field almost everywhere. -/
theorem wholeLineRealL2Total_coe_ae
    (f : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_sq : Integrable (fun x : ℝ => f x ^ 2) volume) :
    ((wholeLineRealL2Total f : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f := by
  rw [wholeLineRealL2Total, dif_pos ⟨hf_meas, hf_sq⟩]
  exact wholeLineRealL2OfSqIntegrable_coe_ae f hf_meas hf_sq
/-- The norm of an `L²` class is the square integral of any real pointwise
representative. -/
theorem wholeLineRealL2_norm_sq_eq_integral_sq_of_aeEq
    (Z : WholeLineRealL2) {f : ℝ → ℝ}
    (hrep : ((Z : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f) :
    ‖Z‖ ^ 2 = ∫ x : ℝ, f x ^ 2 := by
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq Z Z hrep hrep
  rw [real_inner_self_eq_norm_sq] at hinner
  simpa only [pow_two] using hinner.symm
/-- The classical weighted population equation in the form adapted to the
full conjugated moving-heat generator.  The lower-order forcing on the right
is exactly `weightedGeneratorForcing`; no coefficient package is
introduced. -/
theorem weightedPopulationT_eq_spatialGenerator_add_generatorForcing
    (p : CMParams) {T eta c t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu : 0 ≤ coMovingPath c u t x)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    weightedPopulationT eta
        (coMovingMaterialTime c u) t x =
      (weightedPopulationXX eta (coMovingPath c u) U t x +
        (c - 2 * eta) *
          weightedPopulationX eta (coMovingPath c u) U t x +
        (eta ^ 2 - c * eta) *
          weightedPopulation eta (coMovingPath c u) U t x) +
        weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V t x := by
  have hsource :=
    weightedLowerOrderSource_eq_material_sub_principal_of_classical
      p (eta := eta) hsol ht0 htT hTW hu hu1 hv2 hU1 hV2
  have hforcing :=
    weightedLowerOrderSource_sub_growth_eq_generatorForcing
      p (eta := eta) hsol ht0 htT hTW hu (hTW.U_pos x).le
        hu1 hv2 hU1 hV2
  linarith
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Away from the totalization seam at lag zero, every orbit of the
totalized weighted heat semigroup is continuous. -/
theorem weightedMovingHeatL2Semigroup_orbit_continuousAt_of_ne_zero
    {eta c r : ℝ} (Z : WholeLineRealL2) (hr : r ≠ 0) :
    ContinuousAt
      (fun q : ℝ => weightedMovingHeatL2Semigroup eta c q Z) r := by
  rcases lt_or_gt_of_ne hr with hrneg | hrpos
  · have hevent : ∀ᶠ q : ℝ in 𝓝 r, q < 0 := Iio_mem_nhds hrneg
    have heq :
        (fun q : ℝ => weightedMovingHeatL2Semigroup eta c q Z) =ᶠ[𝓝 r]
          fun _ => 0 := by
      filter_upwards [hevent] with q hq
      simp only [weightedMovingHeatL2Semigroup, dif_neg (not_lt.mpr hq.le),
        if_neg (ne_of_lt hq), _root_.zero_apply]
    exact continuousAt_const.congr_of_eventuallyEq heq
  · exact (weightedMovingHeatL2Semigroup_orbit_hasDerivAt
      (eta := eta) (c := c) hrpos Z).continuousAt
/-- Uniform operator bound for the totalized weighted heat semigroup when
both time variables lie in one compact interval. -/
theorem weightedMovingHeatL2Semigroup_norm_apply_le_compact_lag
    {eta c L R r q : ℝ} (hLR : L ≤ R)
    (hr : r ∈ Set.Icc L R) (hq : q ∈ Set.Icc L R)
    (Z : WholeLineRealL2) :
    ‖weightedMovingHeatL2Semigroup eta c (r - q) Z‖ ≤
      Real.exp (|eta ^ 2 - c * eta| * (R - L)) * ‖Z‖ := by
  by_cases hpos : 0 < r - q
  · calc
      ‖weightedMovingHeatL2Semigroup eta c (r - q) Z‖ ≤
          weightedMovingHeatGrowth eta c (r - q) * ‖Z‖ := by
        rw [weightedMovingHeatL2Semigroup_of_pos hpos]
        exact weightedMovingHeatL2Fun_norm_le hpos Z
      _ ≤ Real.exp (|eta ^ 2 - c * eta| * (R - L)) * ‖Z‖ := by
        gcongr
        unfold weightedMovingHeatGrowth
        apply Real.exp_le_exp.mpr
        calc
          (eta ^ 2 - c * eta) * (r - q) ≤
              |eta ^ 2 - c * eta| * (r - q) := by
            exact mul_le_mul_of_nonneg_right (le_abs_self _) hpos.le
          _ ≤ |eta ^ 2 - c * eta| * (R - L) := by
            exact mul_le_mul_of_nonneg_left
              (by linarith [hr.2, hq.1]) (abs_nonneg _)
  · rcases (not_lt.mp hpos).eq_or_lt with hzero | hneg
    · have hz : r - q = 0 := hzero
      rw [hz, weightedMovingHeatL2Semigroup_zero,
        _root_.one_apply_eq_self]
      have hK : (1 : ℝ) ≤
          Real.exp (|eta ^ 2 - c * eta| * (R - L)) := by
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hLR)
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hK (norm_nonneg Z)
    · have hne : r - q ≠ 0 := ne_of_lt hneg
      simp only [weightedMovingHeatL2Semigroup,
        dif_neg (not_lt.mpr hneg.le), if_neg hne,
        _root_.zero_apply, norm_zero]
      exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg Z)
/-- A strongly measurable, uniformly bounded `L²` forcing has a continuous
weighted-heat Duhamel trajectory at every interior time.  The apparent seam
at `q = t` is a singleton and is discarded by dominated convergence. -/
theorem weightedMovingHeatL2Semigroup_duhamel_continuousAt_of_uniform_norm_bound
    {eta c L R a t C : ℝ}
    (hLR : L < R) (ha : a ∈ Set.Ioo L R) (ht : t ∈ Set.Ioo L R)
    {F : ℝ → WholeLineRealL2}
    (hC : 0 ≤ C)
    (hFbound : ∀ q ∈ Set.Icc L R, ‖F q‖ ≤ C)
    (hhist_meas : ∀ r : ℝ, AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
      (volume.restrict (Set.uIoc L R))) :
    ContinuousAt
      (fun r : ℝ => ∫ q in a..r,
        weightedMovingHeatL2Semigroup eta c (r - q) (F q)) t := by
  let K : ℝ := Real.exp (|eta ^ 2 - c * eta| * (R - L)) * C
  have hK0 : 0 ≤ K :=
    mul_nonneg (Real.exp_nonneg _) hC
  have hparam := intervalIntegral.continuousAt_parametric_primitive_of_dominated
    (μ := volume)
    (F := fun r q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
    (bound := fun _ => K) L R (a₀ := a) (b₀ := t) (x₀ := t)
    (fun r => hhist_meas r)
    (by
      have hrmem : ∀ᶠ r : ℝ in 𝓝 t, r ∈ Set.Icc L R :=
        mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Set.Ioo_subset_Icc_self
      filter_upwards [hrmem] with r hr
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with q hq
      have hqIcc : q ∈ Set.Icc L R := by
        rw [Set.uIoc_of_le hLR.le] at hq
        exact ⟨hq.1.le, hq.2⟩
      calc
        ‖weightedMovingHeatL2Semigroup eta c (r - q) (F q)‖ ≤
            Real.exp (|eta ^ 2 - c * eta| * (R - L)) * ‖F q‖ :=
          weightedMovingHeatL2Semigroup_norm_apply_le_compact_lag
            hLR.le hr hqIcc (F q)
        _ ≤ K := by
          dsimp only [K]
          exact mul_le_mul_of_nonneg_left (hFbound q hqIcc)
            (Real.exp_nonneg _))
    intervalIntegrable_const
    (by
      have hne : ∀ᵐ q ∂(volume.restrict (Set.uIoc L R)), q ≠ t :=
        (Measure.ae_ne volume t).filter_mono ae_restrict_le
      filter_upwards [hne] with q hqt
      have hlag : t - q ≠ 0 := sub_ne_zero.mpr hqt.symm
      exact
        ContinuousAt.comp (f := fun r : ℝ => r - q)
          (weightedMovingHeatL2Semigroup_orbit_continuousAt_of_ne_zero
            (F q) hlag)
          (continuousAt_id.sub continuousAt_const))
    ha ht (MeasureTheory.measure_singleton t)
  have hdiag : ContinuousAt (fun r : ℝ => (r, r)) t :=
    continuousAt_id.prodMk continuousAt_id
  have hcomp := ContinuousAt.comp
    (f := fun r : ℝ => (r, r)) hparam hdiag
  exact hcomp
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The final algebraic H² step for a weighted perturbation slice.  Once the
full conjugated generator has been put in L² by the preceding Duhamel
estimate, this turns the classical generator decomposition into the genuine
weighted second-derivative integrability consumed by the Henry energy. -/
theorem weightedPopulationXX_sq_integrable_of_generator
    {eta c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {G : ℝ → ℝ}
    (hWxx_meas : AEStronglyMeasurable
      (weightedPopulationXX eta (coMovingPath c u) U t) volume)
    (hdecomp : ∀ x, G x =
      weightedPopulationXX eta (coMovingPath c u) U t x +
        (c - 2 * eta) *
          weightedPopulationX eta (coMovingPath c u) U t x +
        (eta ^ 2 - c * eta) *
          weightedPopulation eta (coMovingPath c u) U t x)
    (hG2 : Integrable (fun x => G x ^ 2) volume)
    (hW2 : Integrable (fun x =>
      weightedPopulation eta (coMovingPath c u) U t x ^ 2) volume)
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2) volume) :
    Integrable (fun x =>
      weightedPopulationXX eta (coMovingPath c u) U t x ^ 2) volume := by
  exact secondDerivative_sq_integrable_of_generator_decomposition
    (Wxx := weightedPopulationXX eta (coMovingPath c u) U t)
    (W := weightedPopulation eta (coMovingPath c u) U t)
    (Wx := weightedPopulationX eta (coMovingPath c u) U t)
    hWxx_meas hdecomp hG2 hW2 hWx2
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The Bochner history of the weighted moving heat semigroup has the
expected scalar kernel representative.  The endpoint `q = r` is harmless:
inside `Ioc a r` it is removed as a null singleton, so the heat lag is
strictly positive almost everywhere and the interval integral is unchanged.

The local product-integrability premise is precisely the Fubini input on
finite-measure spatial windows; it does not impose a global space-time
`L¹` hypothesis. -/
theorem weightedMovingHeatL2Semigroup_intervalIntegral_coe_ae
    {eta c a r : ℝ} (har : a ≤ r)
    {f : ℝ → ℝ → ℝ} {F : ℝ → WholeLineRealL2}
    (hFrep : ∀ q ∈ Set.Ioc a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q))
    (hDint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
      volume a r)
    (hlocal : ∀ A : Set ℝ, MeasurableSet A →
      (volume : Measure ℝ) A < ⊤ →
      Integrable
        (fun z : ℝ × ℝ => A.indicator
          (weightedMovingHeatEta eta c (r - z.1) (f z.1)) z.2)
        ((volume.restrict (Set.Ioc a r)).prod volume)) :
    ((((∫ q in a..r,
          weightedMovingHeatL2Semigroup eta c (r - q) (F q)) :
        WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun x => ∫ q in a..r,
        weightedMovingHeatEta eta c (r - q) (f q) x) := by
  have hDrep : ∀ᵐ q ∂(volume.restrict (Set.Ioc a r)),
      (((weightedMovingHeatL2Semigroup eta c (r - q) (F q) :
          WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedMovingHeatEta eta c (r - q) (f q)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (Measure.ae_ne volume r).filter_mono ae_restrict_le] with q hq hqr
    have hlag : 0 < r - q := sub_pos.mpr (lt_of_le_of_ne hq.2 hqr)
    rw [weightedMovingHeatL2Semigroup_of_pos hlag]
    exact (weightedMovingHeatL2Fun_coe_ae hlag (F q)).trans
      (Eventually.of_forall fun x =>
        weightedMovingHeatEta_congr_ae (hFrep q hq) x)
  exact wholeLineRealL2_intervalIntegral_coe_ae_of_local_prod_integrable
    har hDint hDrep hlocal
/-- An a.e. pointwise mild restart identity lifts to an equality in
`WholeLineRealL2`.  All representatives and Fubini data are explicit, so
this theorem can be instantiated by the canonical co-moving perturbation
and its exact-weight generator forcing without assuming the generator or a
weighted second derivative. -/
theorem weightedMovingHeatL2Semigroup_mild_restart_eq_of_pointwise
    {eta c a r : ℝ} (har : a < r)
    {z f : ℝ → ℝ → ℝ}
    {Z F : ℝ → WholeLineRealL2}
    (hZa : (((Z a : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] z a))
    (hZr : (((Z r : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] z r))
    (hFrep : ∀ q ∈ Set.Ioc a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q))
    (hDint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
      volume a r)
    (hlocal : ∀ A : Set ℝ, MeasurableSet A →
      (volume : Measure ℝ) A < ⊤ →
      Integrable
        (fun w : ℝ × ℝ => A.indicator
          (weightedMovingHeatEta eta c (r - w.1) (f w.1)) w.2)
        ((volume.restrict (Set.Ioc a r)).prod volume))
    (hpoint : ∀ᵐ x ∂volume,
      z r x = weightedMovingHeatEta eta c (r - a) (z a) x +
        ∫ q in a..r,
          weightedMovingHeatEta eta c (r - q) (f q) x) :
    Z r = weightedMovingHeatL2Semigroup eta c (r - a) (Z a) +
      ∫ q in a..r,
        weightedMovingHeatL2Semigroup eta c (r - q) (F q) := by
  have hlag : 0 < r - a := sub_pos.mpr har
  have hhom :
      (((weightedMovingHeatL2Semigroup eta c (r - a) (Z a) :
          WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedMovingHeatEta eta c (r - a) (z a)) := by
    rw [weightedMovingHeatL2Semigroup_of_pos hlag]
    exact (weightedMovingHeatL2Fun_coe_ae hlag (Z a)).trans
      (Eventually.of_forall fun x =>
        weightedMovingHeatEta_congr_ae hZa x)
  have hduhamel :=
    weightedMovingHeatL2Semigroup_intervalIntegral_coe_ae
      har.le hFrep hDint hlocal
  apply Lp.ext
  filter_upwards [hZr,
    Lp.coeFn_add
      (weightedMovingHeatL2Semigroup eta c (r - a) (Z a))
      (∫ q in a..r,
        weightedMovingHeatL2Semigroup eta c (r - q) (F q)),
    hhom, hduhamel, hpoint] with x hzr hadd hhomx hduhamelx hpointx
  rw [hzr, hadd]
  simp only [Pi.add_apply]
  rw [hhomx, hduhamelx, hpointx]
/-- Canonical-total specialization of the preceding lift.  Exact-weight
square-integrability supplies the endpoint and forcing representatives
internally.  Thus the only evolution premises left visible are the
pointwise mild restart, Bochner integrability of its heat history, and the
local Fubini condition. -/
theorem weightedMovingHeatL2Semigroup_mild_restart_eq_of_pointwise_total
    {eta c a r : ℝ} (har : a < r)
    {z f : ℝ → ℝ → ℝ}
    (hz_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (z q) volume)
    (hz_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => z q x ^ 2) volume)
    (hf_meas : ∀ q ∈ Set.Ioc a r,
      AEStronglyMeasurable (f q) volume)
    (hf_sq : ∀ q ∈ Set.Ioc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hDint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
        (wholeLineRealL2Total (f q))) volume a r)
    (hlocal : ∀ A : Set ℝ, MeasurableSet A →
      (volume : Measure ℝ) A < ⊤ →
      Integrable
        (fun w : ℝ × ℝ => A.indicator
          (weightedMovingHeatEta eta c (r - w.1) (f w.1)) w.2)
        ((volume.restrict (Set.Ioc a r)).prod volume))
    (hpoint : ∀ᵐ x ∂volume,
      z r x = weightedMovingHeatEta eta c (r - a) (z a) x +
        ∫ q in a..r,
          weightedMovingHeatEta eta c (r - q) (f q) x) :
    wholeLineRealL2Total (z r) =
      weightedMovingHeatL2Semigroup eta c (r - a)
          (wholeLineRealL2Total (z a)) +
        ∫ q in a..r,
          weightedMovingHeatL2Semigroup eta c (r - q)
            (wholeLineRealL2Total (f q)) := by
  apply weightedMovingHeatL2Semigroup_mild_restart_eq_of_pointwise
    har
  · exact wholeLineRealL2Total_coe_ae _
      (hz_meas a ⟨le_rfl, har.le⟩)
      (hz_sq a ⟨le_rfl, har.le⟩)
  · exact wholeLineRealL2Total_coe_ae _
      (hz_meas r ⟨har.le, le_rfl⟩)
      (hz_sq r ⟨har.le, le_rfl⟩)
  · intro q hq
    exact wholeLineRealL2Total_coe_ae _ (hf_meas q hq) (hf_sq q hq)
  · exact hDint
  · exact hlocal
  · exact hpoint
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A strong `WholeLineRealL2` limit agrees almost everywhere with an
independently known pointwise limit of the chosen representatives. -/
theorem wholeLineRealL2_limit_coe_ae_of_pointwise
    {Q : ℕ → WholeLineRealL2} {V : WholeLineRealL2}
    {q : ℕ → ℝ → ℝ} {v : ℝ → ℝ}
    (hQ : Tendsto Q atTop (𝓝 V))
    (hrep : ∀ n, (((Q n : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] q n))
    (hpoint : ∀ x, Tendsto (fun n => q n x) atTop (𝓝 (v x))) :
    (((V : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] v) := by
  obtain ⟨ns, hns, hsub⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hQ).exists_seq_tendsto_ae
  have hreps : ∀ᵐ x ∂volume, ∀ n, Q n x = q n x := by
    filter_upwards [countable_iInter_mem.mpr hrep] with x hx
    exact fun n => Set.mem_iInter.mp hx n
  filter_upwards [hsub, hreps] with x hx hrepx
  have hxq : Tendsto (fun i => q (ns i) x) atTop (𝓝 (V x)) := by
    apply hx.congr'
    filter_upwards with i
    exact hrepx (ns i)
  have hxv : Tendsto (fun i => q (ns i) x) atTop (𝓝 (v x)) :=
    (hpoint x).comp hns.tendsto_atTop
  exact tendsto_nhds_unique hxq hxv
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The clamped canonical trajectory represents the scalar field at the
clamped time.  The hypotheses are required only on the closed window. -/
theorem wholeLineRealL2PositiveWindowTrajectory_coe_ae
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ → ℝ}
    (hg_meas : ∀ q ∈ Set.Icc a b,
      AEStronglyMeasurable (g q) volume)
    (hg_sq : ∀ q ∈ Set.Icc a b,
      Integrable (fun x : ℝ => g q x ^ 2) volume)
    (s : ℝ) :
    (((wholeLineRealL2PositiveWindowTrajectory hab g s : WholeLineRealL2) :
        ℝ → ℝ) =ᵐ[volume]
      g (Set.projIcc a b hab s)) := by
  exact wholeLineRealL2Total_coe_ae _
    (hg_meas _ (Set.projIcc a b hab s).2)
    (hg_sq _ (Set.projIcc a b hab s).2)
/-- On the physical window the time clamp is the identity. -/
theorem wholeLineRealL2PositiveWindowTrajectory_coe_ae_of_mem
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ → ℝ}
    (hg_meas : ∀ q ∈ Set.Icc a b,
      AEStronglyMeasurable (g q) volume)
    (hg_sq : ∀ q ∈ Set.Icc a b,
      Integrable (fun x : ℝ => g q x ^ 2) volume)
    {s : ℝ} (hs : s ∈ Set.Icc a b) :
    (((wholeLineRealL2PositiveWindowTrajectory hab g s : WholeLineRealL2) :
        ℝ → ℝ) =ᵐ[volume] g s) := by
  simpa only [Set.projIcc_of_mem hab hs] using
    wholeLineRealL2PositiveWindowTrajectory_coe_ae
      hab hg_meas hg_sq s
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- If the positive-lag weighted generator regularizations of one `L²` datum
converge strongly, then the datum belongs to the right generator domain of
the totalized weighted heat semigroup. -/
theorem weightedMovingHeatL2Semigroup_hasDerivWithinAt_zero_of_generator_tendsto
    {eta c : ℝ} {Z G : WholeLineRealL2}
    (hgen : Tendsto
      (fun r : ℝ => weightedMovingHeatL2Generator eta c r Z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds G)) :
    HasDerivWithinAt
      (fun r : ℝ => weightedMovingHeatL2Semigroup eta c r Z) G
      (Set.Ici 0) 0 := by
  apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (s := Set.Ioi (0 : ℝ))
  · intro r hr
    exact (weightedMovingHeatL2Semigroup_orbit_hasDerivAt
      (eta := eta) (c := c) hr Z).differentiableAt.differentiableWithinAt
  · have hzero := weightedMovingHeatL2Semigroup_tendsto_zero eta c Z
    change Tendsto
      (fun r : ℝ => weightedMovingHeatL2Semigroup eta c r Z)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (weightedMovingHeatL2Semigroup eta c 0 Z))
    simpa only [weightedMovingHeatL2Semigroup_zero,
      _root_.one_apply_eq_self] using hzero
  · exact self_mem_nhdsWithin
  · refine hgen.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (weightedMovingHeatL2Semigroup_orbit_hasDerivAt
      (eta := eta) (c := c) hr Z).deriv.symm
/-- A concrete positive sequence converts a right Hilbert derivative into a
strong sequence of forward slopes.  This is the sequence form consumed by
the representative-identification lemma. -/
theorem hasDerivWithinAt_Ici_forwardSlope_sequence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : ℝ → E} {V : E} {t : ℝ}
    (hZ : HasDerivWithinAt Z V (Set.Ici t) t)
    {eps : ℕ → ℝ}
    (heps_pos : ∀ n, 0 < eps n)
    (heps : Tendsto eps atTop (nhds 0)) :
    Tendsto
      (fun n => (eps n)⁻¹ • (Z (t + eps n) - Z t))
      atTop (nhds V) := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope).1 hZ
  have hset : Set.Ici t \ {t} = Set.Ioi t := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    constructor
    · rintro ⟨hxt, hxne⟩
      exact lt_of_le_of_ne hxt (Ne.symm hxne)
    · intro hxt
      exact ⟨hxt.le, ne_of_gt hxt⟩
  rw [hset] at hslope
  have hadd : Tendsto (fun n => t + eps n) atTop (nhds t) := by
    simpa only [add_zero] using tendsto_const_nhds.add heps
  have haddWithin : Tendsto (fun n => t + eps n) atTop
      (nhdsWithin t (Set.Ioi t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hadd, ?_⟩
    exact Eventually.of_forall fun n => by
      simpa only [mem_Ioi, lt_add_iff_pos_right] using heps_pos n
  have hcomp := hslope.comp haddWithin
  have heq :
      (slope Z t ∘ fun n => t + eps n) =
        fun n => (eps n)⁻¹ • (Z (t + eps n) - Z t) := by
    funext n
    rw [Function.comp_apply, slope_def_module]
    simp only [add_sub_cancel_left]
  rw [← heq]
  exact hcomp
/-- Right-sided Hilbert differentiation of half the squared norm. -/
theorem halfNormSq_hasDerivWithinAt_Ici
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z : ℝ → E} {V : E} {t : ℝ}
    (hZ : HasDerivWithinAt Z V (Set.Ici t) t) :
    HasDerivWithinAt (fun s => (1 / 2 : ℝ) * ‖Z s‖ ^ 2)
      (⟪Z t, V⟫) (Set.Ici t) t := by
  convert hZ.norm_sq.const_mul (1 / 2 : ℝ) using 1 <;> (try rfl)
  ring
/-- Right Hilbert differentiability gives the right derivative of the
concrete whole-line quadratic energy.  Representative equality is needed
only on the same one-sided germ. -/
theorem wholeLineHalfEnergy_hasDerivWithinAt_Ici_of_L2
    {phi phi_t : ℝ → ℝ → ℝ}
    {Z : ℝ → WholeLineRealL2} {V : WholeLineRealL2} {t : ℝ}
    (hZ : HasDerivWithinAt Z V (Set.Ici t) t)
    (hrep : ∀ᶠ s in nhdsWithin t (Set.Ici t),
      ((Z s : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] phi s)
    (hVrep : ((V : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] phi_t t) :
    HasDerivWithinAt (Chemotaxis.Paper1.wholeLineHalfEnergy phi)
      (∫ x : ℝ, phi t x * phi_t t x) (Set.Ici t) t := by
  have hnorm := halfNormSq_hasDerivWithinAt_Ici hZ
  have heq :
      Chemotaxis.Paper1.wholeLineHalfEnergy phi =ᶠ[
        nhdsWithin t (Set.Ici t)]
        fun s => (1 / 2 : ℝ) * ‖Z s‖ ^ 2 := by
    filter_upwards [hrep] with s hs
    exact wholeLineHalfEnergy_eq_halfNormSq_of_aeEq (Z s) hs
  have hrep_t : ((Z t : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] phi t :=
    hrep.self_of_nhdsWithin (Set.mem_Ici.mpr le_rfl)
  have heq_t : Chemotaxis.Paper1.wholeLineHalfEnergy phi t =
      (1 / 2 : ℝ) * ‖Z t‖ ^ 2 :=
    wholeLineHalfEnergy_eq_halfNormSq_of_aeEq (Z t) hrep_t
  have henergy : HasDerivWithinAt
      (Chemotaxis.Paper1.wholeLineHalfEnergy phi) (⟪Z t, V⟫)
      (Set.Ici t) t := (heq.hasDerivWithinAt_iff heq_t).mpr hnorm
  rw [wholeLineIntegral_mul_eq_inner_of_aeEq (Z t) V
    hrep_t hVrep]
  exact henergy
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- The norm of the canonical total `L²` realization is the concrete square
integral whenever the scalar representative is measurable and square
integrable. -/
theorem wholeLineRealL2Total_norm_sq_eq_integral
    {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_sq : Integrable (fun x : ℝ => f x ^ 2) volume) :
    ‖wholeLineRealL2Total f‖ ^ 2 = ∫ x : ℝ, f x ^ 2 := by
  have hrep := wholeLineRealL2Total_coe_ae f hf_meas hf_sq
  rw [wholeLineRealL2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [hrep] with x hx
  rw [hx]
/-- A uniform square budget for scalar representatives gives a uniform norm
budget for their canonical `L²` realizations. -/
theorem wholeLineRealL2Total_norm_le_sqrt_of_integral_sq_le
    {f : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_sq : Integrable (fun x : ℝ => f x ^ 2) volume)
    (hf_le : (∫ x : ℝ, f x ^ 2) ≤ C) :
    ‖wholeLineRealL2Total f‖ ≤ Real.sqrt C := by
  have hnorm := wholeLineRealL2Total_norm_sq_eq_integral hf_meas hf_sq
  have hsqrt0 : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
  have hsqrt_sq : (Real.sqrt C) ^ 2 = C := Real.sq_sqrt hC
  nlinarith [sq_nonneg (‖wholeLineRealL2Total f‖ - Real.sqrt C),
    norm_nonneg (wholeLineRealL2Total f)]
/-- On a finite nonnegative lag window, the concrete weighted heat growth is
bounded by one explicit exponential constant. -/
theorem weightedMovingHeatGrowth_le_exp_abs_mul_of_mem_Icc
    {eta c H lag : ℝ}
    (hlag : lag ∈ Set.Icc (0 : ℝ) H) :
    weightedMovingHeatGrowth eta c lag ≤
      Real.exp (|eta ^ 2 - c * eta| * H) := by
  unfold weightedMovingHeatGrowth
  apply Real.exp_le_exp.mpr
  calc
    (eta ^ 2 - c * eta) * lag ≤
        |eta ^ 2 - c * eta| * lag := by
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hlag.1
    _ ≤ |eta ^ 2 - c * eta| * H := by
      exact mul_le_mul_of_nonneg_left hlag.2 (abs_nonneg _)
/-- Static exact-weight forcing square bounds and measurability of the heat
history imply its Bochner interval-integrability.  The time-measurability
premise is deliberately stated for the composed heat history: it is the
separate history-section issue, while all norm and integrability estimates
are discharged here from the scalar square budget. -/
theorem weightedMovingHeatL2Semigroup_intervalIntegrable_of_uniform_square_bound
    {eta c a r C : ℝ} (har : a ≤ r) (hC : 0 ≤ C)
    {f : ℝ → ℝ → ℝ}
    (hf_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (f q) volume)
    (hf_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, f q x ^ 2) ≤ C)
    (hhist_meas : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
        (wholeLineRealL2Total (f q)))
      (volume.restrict (Set.Icc a r))) :
    IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
        (wholeLineRealL2Total (f q))) volume a r := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le har]
  apply IntegrableOn.of_bound measure_Icc_lt_top hhist_meas
    (Real.exp (|eta ^ 2 - c * eta| * (r - a)) * Real.sqrt C)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
  have hlag : r - q ∈ Set.Icc (0 : ℝ) (r - a) := by
    constructor <;> linarith [hq.1, hq.2]
  have hsource : ‖wholeLineRealL2Total (f q)‖ ≤ Real.sqrt C :=
    wholeLineRealL2Total_norm_le_sqrt_of_integral_sq_le hC
      (hf_meas q hq) (hf_sq q hq) (hf_le q hq)
  rcases hlag.1.eq_or_lt with hzero | hpos
  · have hzero' : r - q = 0 := hzero.symm
    rw [hzero', weightedMovingHeatL2Semigroup_zero,
      _root_.one_apply_eq_self]
    exact hsource.trans (by
      simpa using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤
            Real.exp (|eta ^ 2 - c * eta| * (r - a)) by
          rw [← Real.exp_zero]
          apply Real.exp_le_exp.mpr
          exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr har))
        (Real.sqrt_nonneg C))
  · calc
      ‖weightedMovingHeatL2Semigroup eta c (r - q)
          (wholeLineRealL2Total (f q))‖ ≤
          weightedMovingHeatGrowth eta c (r - q) *
            ‖wholeLineRealL2Total (f q)‖ :=
        by
          rw [weightedMovingHeatL2Semigroup_of_pos hpos]
          exact weightedMovingHeatL2Fun_norm_le hpos _
      _ ≤ Real.exp (|eta ^ 2 - c * eta| * (r - a)) *
          Real.sqrt C := by
        gcongr
        exact weightedMovingHeatGrowth_le_exp_abs_mul_of_mem_Icc
          hlag
/-- The two measure-theoretic hypotheses required by the pointwise-to-`L²`
restart lift follow together from one uniform exact-weight square budget.
Only time measurability of the `L²` history and joint measurability of its
scalar representative remain explicit. -/
theorem weightedMovingHeat_generatorRestart_data_of_uniform_square_bound
    {eta c a r C : ℝ} (har : a ≤ r) (hC : 0 ≤ C)
    {f : ℝ → ℝ → ℝ}
    (hf_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (f q) volume)
    (hf_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, f q x ^ 2) ≤ C)
    (hhist_meas : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
        (wholeLineRealL2Total (f q)))
      (volume.restrict (Set.Icc a r)))
    (hjoint : AEStronglyMeasurable
      (fun z : ℝ × ℝ =>
        weightedMovingHeatEta eta c (r - z.1) (f z.1) z.2)
      ((volume.restrict (Set.Ioc a r)).prod volume)) :
    IntervalIntegrable
        (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
          (wholeLineRealL2Total (f q))) volume a r ∧
      ∀ A : Set ℝ, MeasurableSet A →
        (volume : Measure ℝ) A < ⊤ →
        Integrable
          (fun z : ℝ × ℝ => A.indicator
            (weightedMovingHeatEta eta c (r - z.1) (f z.1)) z.2)
          ((volume.restrict (Set.Ioc a r)).prod volume) := by
  refine ⟨weightedMovingHeatL2Semigroup_intervalIntegrable_of_uniform_square_bound
      har hC hf_meas hf_sq hf_le hhist_meas, ?_⟩
  intro A hA hAfin
  exact weightedMovingHeatEta_history_local_prod_integrable_of_uniform_square_bound
    har hC hf_meas hf_sq hf_le hjoint A hA hAfin
/-- Fully assembled pointwise-to-`L²` restart lift under a uniform
exact-weight forcing square budget.  This theorem removes both Bochner
integrability and local Fubini from downstream generator-restart proofs. -/
theorem weightedMovingHeatL2Semigroup_mild_restart_eq_of_pointwise_total_of_uniform_square_bound
    {eta c a r C : ℝ} (har : a < r) (hC : 0 ≤ C)
    {z f : ℝ → ℝ → ℝ}
    (hz_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (z q) volume)
    (hz_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => z q x ^ 2) volume)
    (hf_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (f q) volume)
    (hf_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, f q x ^ 2) ≤ C)
    (hhist_meas : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
        (wholeLineRealL2Total (f q)))
      (volume.restrict (Set.Icc a r)))
    (hjoint : AEStronglyMeasurable
      (fun w : ℝ × ℝ =>
        weightedMovingHeatEta eta c (r - w.1) (f w.1) w.2)
      ((volume.restrict (Set.Ioc a r)).prod volume))
    (hpoint : ∀ᵐ x ∂volume,
      z r x = weightedMovingHeatEta eta c (r - a) (z a) x +
        ∫ q in a..r,
          weightedMovingHeatEta eta c (r - q) (f q) x) :
    wholeLineRealL2Total (z r) =
      weightedMovingHeatL2Semigroup eta c (r - a)
          (wholeLineRealL2Total (z a)) +
        ∫ q in a..r,
          weightedMovingHeatL2Semigroup eta c (r - q)
            (wholeLineRealL2Total (f q)) := by
  have hdata :=
    weightedMovingHeat_generatorRestart_data_of_uniform_square_bound
      har.le hC hf_meas hf_sq hf_le hhist_meas hjoint
  exact weightedMovingHeatL2Semigroup_mild_restart_eq_of_pointwise_total
    har hz_meas hz_sq
      (fun q hq => hf_meas q ⟨hq.1.le, hq.2⟩)
      (fun q hq => hf_sq q ⟨hq.1.le, hq.2⟩)
      hdata.1 hdata.2 hpoint
/-- Uniform operator bound for the totalized weighted heat semigroup on a
compact nonnegative lag window. -/
theorem weightedMovingHeatL2Semigroup_norm_apply_le_on_lag_window
    {eta c H lag : ℝ} (hlag : lag ∈ Set.Icc (0 : ℝ) H)
    (Z : WholeLineRealL2) :
    ‖weightedMovingHeatL2Semigroup eta c lag Z‖ ≤
      Real.exp (|eta ^ 2 - c * eta| * H) * ‖Z‖ := by
  rcases hlag.1.eq_or_lt with hzero | hpos
  · have hzero' : lag = 0 := hzero.symm
    rw [hzero', weightedMovingHeatL2Semigroup_zero,
      _root_.one_apply_eq_self]
    have hK : (1 : ℝ) ≤ Real.exp (|eta ^ 2 - c * eta| * H) := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      exact mul_nonneg (abs_nonneg _) (hlag.1.trans hlag.2)
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hK (norm_nonneg Z)
  · calc
      ‖weightedMovingHeatL2Semigroup eta c lag Z‖ ≤
          weightedMovingHeatGrowth eta c lag * ‖Z‖ := by
        rw [weightedMovingHeatL2Semigroup_of_pos hpos]
        exact weightedMovingHeatL2Fun_norm_le hpos Z
      _ ≤ Real.exp (|eta ^ 2 - c * eta| * H) * ‖Z‖ := by
        exact mul_le_mul_of_nonneg_right
          (weightedMovingHeatGrowth_le_exp_abs_mul_of_mem_Icc hlag)
          (norm_nonneg Z)
/-- A strongly measurable `L²` forcing history with one uniform norm
budget has an interval-integrable heat history on every finite restart
window.  This is the Hilbert-valued counterpart of the scalar square-budget
producer above. -/
theorem weightedMovingHeatL2Semigroup_intervalIntegrable_of_uniform_norm_bound
    {eta c a r K : ℝ} (har : a ≤ r) (hK : 0 ≤ K)
    {F : ℝ → WholeLineRealL2}
    (hF : ∀ q ∈ Set.Icc a r, ‖F q‖ ≤ K)
    (hhist_meas : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
      (volume.restrict (Set.Icc a r))) :
    IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
      volume a r := by
  have _ := hK
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le har]
  apply IntegrableOn.of_bound measure_Icc_lt_top hhist_meas
    (Real.exp (|eta ^ 2 - c * eta| * (r - a)) * K)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
  have hlag : r - q ∈ Set.Icc (0 : ℝ) (r - a) := by
    constructor <;> linarith [hq.1, hq.2]
  exact (weightedMovingHeatL2Semigroup_norm_apply_le_on_lag_window
    (eta := eta) (c := c) hlag (F q)).trans
      (mul_le_mul_of_nonneg_left (hF q hq) (Real.exp_nonneg _))
/-- The homogeneous weighted-heat orbit is continuous on every closed
forward time window, including its zero-lag endpoint.  At the endpoint this
is precisely strong continuity of the semigroup on `L²`; away from it the
already constructed positive-lag derivative gives ordinary continuity. -/
theorem weightedMovingHeatL2Semigroup_homogeneous_continuousOn
    {eta c a r : ℝ} (har : a ≤ r) (Z₀ : WholeLineRealL2) :
    ContinuousOn
      (fun t : ℝ => weightedMovingHeatL2Semigroup eta c (t - a) Z₀)
      (Set.Icc a r) := by
  have _ := har
  intro t ht
  by_cases hta : t = a
  · subst t
    rw [Metric.continuousWithinAt_iff]
    intro eps heps
    have hzero := weightedMovingHeatL2Semigroup_tendsto_zero eta c Z₀
    have hevent := (Metric.tendsto_nhds.1 hzero) eps heps
    change {s : ℝ |
      dist (weightedMovingHeatL2Semigroup eta c s Z₀) Z₀ < eps} ∈
        𝓝[Set.Ioi (0 : ℝ)] 0 at hevent
    obtain ⟨delta, hdelta, hball⟩ :=
      Metric.mem_nhdsWithin_iff.mp hevent
    refine ⟨delta, hdelta, ?_⟩
    intro y hy hydist
    by_cases hya : y = a
    · simpa only [hya, sub_self, dist_self] using heps
    · have hay : a < y := lt_of_le_of_ne hy.1 (Ne.symm hya)
      have hlag_mem : y - a ∈ Metric.ball (0 : ℝ) delta ∩ Set.Ioi 0 := by
        constructor
        · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
          exact hydist
        · exact sub_pos.mpr hay
      have hclose := hball hlag_mem
      have hsimpa := hclose; simp only [sub_self, weightedMovingHeatL2Semigroup_zero,
        _root_.one_apply_eq_self] at hsimpa ⊢; exact hsimpa
  · have hlag : t - a ≠ 0 := sub_ne_zero.mpr hta
    exact (ContinuousAt.comp
      (f := fun q : ℝ => q - a)
      (weightedMovingHeatL2Semigroup_orbit_continuousAt_of_ne_zero Z₀ hlag)
      (continuousAt_id.sub continuousAt_const)).continuousWithinAt
/-- Uniformly bounded measurable forcing gives continuity of the complete
undamped full-generator candidate on every compact window strictly inside
the ambient forcing window.  Thus continuity is not an independent analytic
input to damping removal. -/
theorem weightedMovingHeatFullGeneratorCandidate_continuousOn_of_uniform_norm_bound
    {eta c L R a r K : ℝ}
    (hLa : L < a) (har : a ≤ r) (hrR : r < R)
    {F : ℝ → WholeLineRealL2} (Z₀ : WholeLineRealL2)
    (hK : 0 ≤ K)
    (hF : ∀ q ∈ Set.Icc L R, ‖F q‖ ≤ K)
    (hhist_meas : ∀ t : ℝ, AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (t - q) (F q))
      (volume.restrict (Set.uIoc L R))) :
    ContinuousOn
      (weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F)
      (Set.Icc a r) := by
  have hLR : L < R := hLa.trans_le (har.trans hrR.le)
  have hhom := weightedMovingHeatL2Semigroup_homogeneous_continuousOn
    (eta := eta) (c := c) har Z₀
  intro t ht
  have htLR : t ∈ Set.Ioo L R := by
    constructor <;> linarith [ht.1, ht.2]
  have hduhamel :=
    weightedMovingHeatL2Semigroup_duhamel_continuousAt_of_uniform_norm_bound
      (eta := eta) (c := c) hLR (show a ∈ Set.Ioo L R by
        constructor <;> linarith) htLR hK hF hhist_meas
  exact (hhom t ht).add hduhamel.continuousWithinAt
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A square-integrable concrete conjugated generator, together with the
already-established value and first-derivative estimates, gives both the
weighted second derivative and the diffusion density `W * Wxx` in `L2` and
`L1`, respectively. -/
theorem weightedPopulationXX_and_diffusion_integrable_of_spatialGenerator_sq
    {eta c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hU2 : ContDiff ℝ 2 U)
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) *
        |coMovingPath c u t x - U x| ^ 2))
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2))
    (hgenerator2 : Integrable (fun x =>
      (weightedPopulationXX eta (coMovingPath c u) U t x +
        (c - 2 * eta) *
          weightedPopulationX eta (coMovingPath c u) U t x +
        (eta ^ 2 - c * eta) *
          weightedPopulation eta (coMovingPath c u) U t x) ^ 2)) :
    Integrable (fun x =>
        weightedPopulationXX eta (coMovingPath c u) U t x ^ 2) ∧
      Integrable (fun x =>
        weightedPopulation eta (coMovingPath c u) U t x *
          weightedPopulationXX eta (coMovingPath c u) U t x) := by
  have hWxxMeas : AEStronglyMeasurable
      (weightedPopulationXX eta (coMovingPath c u) U t) volume :=
    (weightedPopulationXX_continuous hu2 hU2).aestronglyMeasurable
  have hW2 : Integrable (fun x =>
      weightedPopulation eta (coMovingPath c u) U t x ^ 2) :=
    weightedPopulation_sq_integrable_of_weighted_difference hclose
  have hWxx2 : Integrable (fun x =>
      weightedPopulationXX eta (coMovingPath c u) U t x ^ 2) := by
    exact weightedPopulationXX_sq_integrable_of_generator
      (G := fun x =>
        weightedPopulationXX eta (coMovingPath c u) U t x +
          (c - 2 * eta) *
            weightedPopulationX eta (coMovingPath c u) U t x +
          (eta ^ 2 - c * eta) *
            weightedPopulation eta (coMovingPath c u) U t x)
      hWxxMeas (fun _ => rfl) hgenerator2 hW2 hWx2
  exact ⟨hWxx2,
    weightedPopulation_mul_XX_integrable_of_XX_sq
      hu2 hU2 hclose hWxx2⟩
/-- The companion product `Wx * Wxx` is integrable once both factors are
square integrable.  It is useful for later differentiated estimates, though
the diffusion term in the current Henry energy consumes `W * Wxx`. -/
theorem weightedPopulationX_mul_XX_integrable_of_XX_sq
    {eta c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hU2 : ContDiff ℝ 2 U)
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2))
    (hWxx2 : Integrable (fun x =>
      weightedPopulationXX eta (coMovingPath c u) U t x ^ 2)) :
    Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x *
        weightedPopulationXX eta (coMovingPath c u) U t x) := by
  have hWxCont : Continuous
      (weightedPopulationX eta (coMovingPath c u) U t) :=
    continuous_iff_continuousAt.mpr fun x =>
      (weightedPopulationX_space_hasDerivAt
        (η := eta) (t := t) (x := x)
        (u := coMovingPath c u) (U := U) hu2 hU2).continuousAt
  have hWxxCont : Continuous
      (weightedPopulationXX eta (coMovingPath c u) U t) :=
    weightedPopulationXX_continuous hu2 hU2
  exact integrable_mul_of_sq_integrable_of_continuous
    hWxCont hWxxCont hWx2 hWxx2
/-- Complete diffusion data from a concrete conjugated-generator `L2`
estimate.  Besides the two product integrability statements, this records
the exact whole-line integration-by-parts identity consumed in the energy
calculation. -/
theorem weightedPopulation_diffusion_data_of_spatialGenerator_sq
    {eta c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hU2 : ContDiff ℝ 2 U)
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) *
        |coMovingPath c u t x - U x| ^ 2))
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2))
    (hgenerator2 : Integrable (fun x =>
      (weightedPopulationXX eta (coMovingPath c u) U t x +
        (c - 2 * eta) *
          weightedPopulationX eta (coMovingPath c u) U t x +
        (eta ^ 2 - c * eta) *
          weightedPopulation eta (coMovingPath c u) U t x) ^ 2)) :
    Integrable (fun x =>
        weightedPopulationXX eta (coMovingPath c u) U t x ^ 2) ∧
      Integrable (fun x =>
        weightedPopulationX eta (coMovingPath c u) U t x *
          weightedPopulationXX eta (coMovingPath c u) U t x) ∧
      Integrable (fun x =>
        weightedPopulation eta (coMovingPath c u) U t x *
          weightedPopulationXX eta (coMovingPath c u) U t x) ∧
      (∫ x, weightedPopulation eta (coMovingPath c u) U t x *
          weightedPopulationXX eta (coMovingPath c u) U t x) =
        -∫ x, weightedPopulationX eta (coMovingPath c u) U t x ^ 2 := by
  obtain ⟨hWxx2, hWWxx⟩ :=
    weightedPopulationXX_and_diffusion_integrable_of_spatialGenerator_sq
      hu2 hU2 hclose hWx2 hgenerator2
  have hWxWxx := weightedPopulationX_mul_XX_integrable_of_XX_sq
    hu2 hU2 hWx2 hWxx2
  have hW2 : Integrable (fun x =>
      weightedPopulation eta (coMovingPath c u) U t x ^ 2) :=
    weightedPopulation_sq_integrable_of_weighted_difference hclose
  obtain ⟨_hWxW, hdecayBot, hdecayTop, _hW2Bot, _hW2Top⟩ :=
    weightedPopulation_spatial_product_data
      hu2 hU2 hW2 hWx2 hWWxx
  have hgrad : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x *
        weightedPopulationX eta (coMovingPath c u) U t x) := by
    simpa only [pow_two] using hWx2
  have hibp := weightedPopulation_diffusion_ibp
    hu2 hU2 hWWxx hgrad hdecayBot hdecayTop
  exact ⟨hWxx2, hWxWxx, hWWxx, hibp⟩
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- A constant pointwise norm bound gives the sharp interval-length bound
for a Bochner interval integral. -/
theorem intervalIntegral_norm_le_const_mul_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b C : ℝ} (hab : a ≤ b) {G : ℝ → E}
    (hG : ∀ q ∈ Set.Icc a b, ‖G q‖ ≤ C) :
    ‖∫ q in a..b, G q‖ ≤ C * (b - a) := by
  have hraw := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := G) (C := C) (a := a) (b := b) (fun q hq => by
      apply hG q
      rw [Set.uIoc_of_le hab] at hq
      exact ⟨hq.1.le, hq.2⟩)
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hraw
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- A continuous `L²` state with right derivatives has an ordinary
quadratic-energy derivative when the scalar state--velocity pairing is
continuous. -/
theorem wholeLineHalfEnergy_hasDerivAt_of_continuous_right_pairing_L2
    {phi phi_t : ℝ → ℝ → ℝ}
    {Z V : ℝ → WholeLineRealL2} {a b t : ℝ} {o : Set ℝ}
    (hat : a < t) (htb : t < b)
    (ho : IsOpen o) (hsub : Set.Icc a b ⊆ o)
    (hZcont : ContinuousOn Z o)
    (hpair : ∀ q ∈ o,
      ContinuousAt (fun s => ⟪Z s, V s⟫) q)
    (hZright : ∀ q ∈ Set.Ico a b,
      HasDerivWithinAt Z (V q) (Set.Ici q) q)
    (hrep : ∀ q ∈ o,
      ((Z q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] phi q)
    (hVrep : ∀ q ∈ o,
      ((V q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] phi_t q) :
    HasDerivAt (Chemotaxis.Paper1.wholeLineHalfEnergy phi)
      (∫ x : ℝ, phi t x * phi_t t x) t := by
  let D : ℝ → ℝ := fun q => ⟪Z q, V q⟫
  have hfcont : ContinuousOn
      (Chemotaxis.Paper1.wholeLineHalfEnergy phi) (Set.Icc a b) := by
    have hquad : ContinuousOn
        (fun q => (1 / 2 : ℝ) * ‖Z q‖ ^ 2) (Set.Icc a b) :=
      continuousOn_const.mul (((hZcont.mono hsub).norm).pow 2)
    apply hquad.congr
    intro q hq
    exact wholeLineHalfEnergy_eq_halfNormSq_of_aeEq
      (Z q) (hrep q (hsub hq))
  have hDcont : ∀ q ∈ o, ContinuousAt D q := by
    intro q hq
    exact hpair q hq
  have hright : ∀ q ∈ Set.Ico a b,
      HasDerivWithinAt (Chemotaxis.Paper1.wholeLineHalfEnergy phi)
        (D q) (Set.Ici q) q := by
    intro q hq
    have hqIcc : q ∈ Set.Icc a b := ⟨hq.1, hq.2.le⟩
    have hqo : q ∈ o := hsub hqIcc
    have hopen : ∀ᶠ s in nhds q, s ∈ o := ho.mem_nhds hqo
    have hopenWithin : ∀ᶠ s in nhdsWithin q (Set.Ici q), s ∈ o :=
      hopen.filter_mono inf_le_left
    have hrightIntegral := wholeLineHalfEnergy_hasDerivWithinAt_Ici_of_L2
      (hZright q hq)
      (by
        filter_upwards [hopenWithin] with s hs
        exact hrep s hs)
      (hVrep q hqo)
    have hinter : (∫ x : ℝ, phi q x * phi_t q x) = D q :=
      wholeLineIntegral_mul_eq_inner_of_aeEq (Z q) (V q)
        (hrep q hqo) (hVrep q hqo)
    rwa [hinter] at hrightIntegral
  have hscalar : HasDerivAt
      (Chemotaxis.Paper1.wholeLineHalfEnergy phi) (D t) t :=
    hasDerivAt_of_continuous_right_derivative_on_Icc
      hat htb hfcont ho hsub hDcont hright
  have htIcc : t ∈ Set.Icc a b := ⟨hat.le, htb.le⟩
  have hto : t ∈ o := hsub htIcc
  have hinter : (∫ x : ℝ, phi t x * phi_t t x) = D t :=
    wholeLineIntegral_mul_eq_inner_of_aeEq (Z t) (V t)
      (hrep t hto) (hVrep t hto)
  rwa [hinter]
/-- Canonical-total specialization of the scalar-pairing upgrade. -/
theorem wholeLineHalfEnergy_hasDerivAt_of_continuous_right_pairing_canonicalL2
    {phi phi_t : ℝ → ℝ → ℝ}
    {V : ℝ → WholeLineRealL2} {a b t : ℝ} {o : Set ℝ}
    (hat : a < t) (htb : t < b)
    (ho : IsOpen o) (hsub : Set.Icc a b ⊆ o)
    (hphi_meas : ∀ q ∈ o, AEStronglyMeasurable (phi q) volume)
    (hphi_sq : ∀ q ∈ o, Integrable (fun x : ℝ => phi q x ^ 2) volume)
    (hZcont : ContinuousOn (fun q => wholeLineRealL2Total (phi q)) o)
    (hpair : ∀ q ∈ o, ContinuousAt
      (fun s => ⟪wholeLineRealL2Total (phi s), V s⟫) q)
    (hZright : ∀ q ∈ Set.Ico a b,
      HasDerivWithinAt (fun s => wholeLineRealL2Total (phi s))
        (V q) (Set.Ici q) q)
    (hVrep : ∀ q ∈ o,
      ((V q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] phi_t q) :
    HasDerivAt (Chemotaxis.Paper1.wholeLineHalfEnergy phi)
      (∫ x : ℝ, phi t x * phi_t t x) t := by
  apply wholeLineHalfEnergy_hasDerivAt_of_continuous_right_pairing_L2
    hat htb ho hsub hZcont hpair hZright
  · intro q hq
    exact wholeLineRealL2Total_coe_ae (phi q)
      (hphi_meas q hq) (hphi_sq q hq)
  · exact hVrep
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- A positive-lag heat orbit remains continuous when its datum varies
continuously. -/
theorem weightedMovingHeatL2Semigroup_variableDatum_continuousAt_of_pos
    {eta c tau q0 : ℝ} (hpos : 0 < tau - q0)
    {F : ℝ → WholeLineRealL2} (hF : ContinuousAt F q0) :
    ContinuousAt
      (fun q => weightedMovingHeatL2Semigroup eta c (tau - q) (F q))
      q0 := by
  let r0 : ℝ := tau - q0
  let l : ℝ := r0 / 2
  let R : ℝ := 2 * r0
  let C : ℝ := Real.exp (|eta ^ 2 - c * eta| * R)
  let D : ℝ → WholeLineRealL2 := fun q =>
    weightedMovingHeatL2Semigroup eta c (tau - q) (F q - F q0)
  have hr0 : 0 < r0 := by simpa only [r0] using hpos
  have hl : 0 < l := by dsimp only [l]; linarith
  have hR : 0 ≤ R := by dsimp only [R]; linarith
  have hlag : Tendsto (fun q : ℝ => tau - q) (𝓝 q0) (𝓝 r0) := by
    exact continuousAt_const.sub continuousAt_id
  have hnear : ∀ᶠ q : ℝ in 𝓝 q0, tau - q ∈ Set.Ioo l R :=
    hlag (Ioo_mem_nhds (by dsimp only [l]; linarith)
      (by dsimp only [R]; linarith))
  have hdiff : Tendsto (fun q : ℝ => F q - F q0) (𝓝 q0) (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℝ => F q0) (𝓝 q0) (𝓝 (F q0)) :=
      tendsto_const_nhds
    have hraw : Tendsto (fun q : ℝ => F q - F q0) (𝓝 q0)
        (𝓝 (F q0 - F q0)) := hF.sub hconst
    simpa only [sub_self] using hraw
  have hdiff_norm : Tendsto (fun q : ℝ => ‖F q - F q0‖)
      (𝓝 q0) (𝓝 0) := by
    simpa only [norm_zero] using hdiff.norm
  have hmajor : Tendsto (fun q : ℝ => C * ‖F q - F q0‖)
      (𝓝 q0) (𝓝 0) := by
    simpa only [mul_zero] using hdiff_norm.const_mul C
  have hD0 : Tendsto D (𝓝 q0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun q => norm_nonneg (D q)) ?_
      hmajor
    filter_upwards [hnear] with q hq
    have hlagIcc : tau - q ∈ Set.Icc (0 : ℝ) R :=
      ⟨hl.le.trans hq.1.le, hq.2.le⟩
    exact
      (weightedMovingHeatL2Semigroup_norm_apply_le_on_lag_window
        (eta := eta) (c := c) hlagIcc (F q - F q0)).trans_eq rfl
  have hfixed : ContinuousAt
      (fun q : ℝ => weightedMovingHeatL2Semigroup eta c (tau - q) (F q0))
      q0 := by
    have horbit :=
      (weightedMovingHeatL2Semigroup_orbit_continuousAt_of_ne_zero
        (eta := eta) (c := c) (F q0) hr0.ne').tendsto.comp hlag
    exact horbit
  have hsum := hD0.add hfixed
  have hsimpa := hsum; simp only [D, map_sub, sub_add_cancel, zero_add] at hsimpa ⊢; exact hsimpa
/-- A continuous forcing gives a continuous terminal heat history before
the terminal slice. -/
theorem weightedMovingHeatL2Semigroup_terminal_history_continuousOn_Iio
    {eta c tau : ℝ} {F : ℝ → WholeLineRealL2} (hF : Continuous F) :
    ContinuousOn
      (fun q => weightedMovingHeatL2Semigroup eta c (tau - q) (F q))
      (Set.Iio tau) := by
  intro q hq
  exact
    (weightedMovingHeatL2Semigroup_variableDatum_continuousAt_of_pos
      (eta := eta) (c := c) (sub_pos.mpr hq) hF.continuousAt).continuousWithinAt
/-- The terminal heat history of a continuous forcing is strongly
measurable.  Its sole totalization seam is a null singleton. -/
theorem weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable
    {eta c tau : ℝ} {F : ℝ → WholeLineRealL2} (hF : Continuous F) :
    AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (tau - q) (F q))
      volume := by
  let G : ℝ → WholeLineRealL2 := fun q =>
    weightedMovingHeatL2Semigroup eta c (tau - q) (F q)
  have hGlt : AEStronglyMeasurable G (volume.restrict (Set.Iio tau)) :=
    (weightedMovingHeatL2Semigroup_terminal_history_continuousOn_Iio
      (eta := eta) (c := c) (tau := tau) hF).aestronglyMeasurable
        measurableSet_Iio
  have hind : AEStronglyMeasurable ((Set.Iio tau).indicator G) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Iio).2 hGlt
  refine hind.congr ?_
  filter_upwards [Measure.ae_ne volume tau] with q hq
  by_cases hlt : q < tau
  · simp [Set.indicator, hlt, G]
  · have hgt : tau < q := lt_of_le_of_ne (le_of_not_gt hlt) hq.symm
    have hlag : tau - q < 0 := sub_neg.mpr hgt
    simp [Set.indicator, hlt, G, weightedMovingHeatL2Semigroup,
      not_lt.mpr hlag.le, hlag.ne]
/-- A continuous forcing with a uniform norm bound has an integrable heat
history on a finite forward interval. -/
theorem weightedMovingHeatL2Semigroup_intervalIntegrable_of_continuous_bound
    {eta c a r K : ℝ} (har : a ≤ r) (hK : 0 ≤ K)
    {F : ℝ → WholeLineRealL2} (hF : Continuous F)
    (hFbound : ∀ q ∈ Set.Icc a r, ‖F q‖ ≤ K) :
    IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
      volume a r := by
  apply weightedMovingHeatL2Semigroup_intervalIntegrable_of_uniform_norm_bound
    har hK hFbound
  exact
    (weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable
      (eta := eta) (c := c) (tau := r) hF).mono_measure
      Measure.restrict_le_self
/-- Continuity alone supplies the compact-interval norm bound, hence every
finite forward terminal heat history is interval-integrable. -/
theorem weightedMovingHeatL2Semigroup_intervalIntegrable_of_continuous
    {eta c a r : ℝ} (har : a ≤ r)
    {F : ℝ → WholeLineRealL2} (hF : Continuous F) :
    IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
      volume a r := by
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hF.continuousOn.norm
  let K : ℝ := max B 0
  have hK : 0 ≤ K := le_max_right _ _
  have hFbound : ∀ q ∈ Set.Icc a r, ‖F q‖ ≤ K := by
    intro q hq
    exact (hB (Set.mem_image_of_mem _ hq)).trans (le_max_left _ _)
  exact weightedMovingHeatL2Semigroup_intervalIntegrable_of_continuous_bound
    har hK hF hFbound
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- A strongly measurable `L²` datum trajectory has a strongly measurable
terminal weighted-heat history on every compact time interval. -/
theorem weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable_of_stronglyMeasurable
    {eta c tau a r : ℝ} {G : ℝ → WholeLineRealL2}
    (hG : StronglyMeasurable G) :
    AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (tau - q) (G q))
      (volume.restrict (Set.Icc a r)) := by
  induction G, hG using StronglyMeasurable.induction with
  | ind Z hs =>
      have hbase : AEStronglyMeasurable
          (fun q => weightedMovingHeatL2Semigroup eta c (tau - q) Z)
          (volume.restrict (Set.Icc a r)) :=
        (weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable
          (eta := eta) (c := c) (tau := tau)
          (F := fun _ : ℝ => Z) continuous_const).mono_measure
            Measure.restrict_le_self
      have hind := hbase.indicator hs
      exact hind.congr (Eventually.of_forall fun q => by
        simp only [Set.indicator]
        split
        · rfl
        · exact (map_zero
            (weightedMovingHeatL2Semigroup eta c (tau - q))).symm)
  | add hF hG hFG hdis ihF ihG =>
      exact (ihF.add ihG).congr (Eventually.of_forall fun q => by
        simp only [Pi.add_apply, map_add])
  | lim hF hG ih hlim =>
      apply aestronglyMeasurable_of_tendsto_ae atTop ih
      exact Eventually.of_forall fun q => by
        exact Filter.Tendsto.comp
                  ((weightedMovingHeatL2Semigroup eta c (tau - q)).continuous.tendsto
                    _) (hlim q)
/-- An almost-everywhere strongly measurable `L²` datum trajectory has a
measurable terminal weighted-heat history.  This is the continuity-free
history interface used by bounded restart arguments. -/
theorem weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable_of_aestronglyMeasurable
    {eta c tau a r : ℝ} {G : ℝ → WholeLineRealL2}
    (hG : AEStronglyMeasurable G volume) :
    AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (tau - q) (G q))
      (volume.restrict (Set.Icc a r)) := by
  let Gm : ℝ → WholeLineRealL2 := hG.mk G
  have hm : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (tau - q) (Gm q))
      (volume.restrict (Set.Icc a r)) :=
    weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable_of_stronglyMeasurable
      (eta := eta) (c := c) (tau := tau) (a := a) (r := r)
      hG.stronglyMeasurable_mk
  apply hm.congr
  filter_upwards [hG.ae_eq_mk.filter_mono ae_restrict_le]
    with q hq
  rw [show Gm q = G q by simpa only [Gm] using hq.symm]
/-- Joint measurability of a scalar source gives strong measurability of its
weighted-heat history.  This is the scalar product-space companion to the
preceding Hilbert-valued history theorem. -/
theorem weightedMovingHeatEta_history_stronglyMeasurable_of_joint_measurable_bounded
    {eta c tau : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    StronglyMeasurable
      (fun z : ℝ × ℝ =>
        weightedMovingHeatEta eta c (tau - z.1) (f z.1) z.2) := by
  let raw : (ℝ × ℝ) × ℝ → ℝ := fun z =>
    weightedMovingHeatMarkovKernel eta c (tau - z.1.1) z.1.2 z.2 *
      f z.1.1 z.2
  have hraw : StronglyMeasurable raw := by
    apply Measurable.stronglyMeasurable
    dsimp only [raw, weightedMovingHeatMarkovKernel, heatKernel]
    fun_prop
  have hint : StronglyMeasurable
      (fun z : ℝ × ℝ => ∫ y : ℝ, raw (z, y)) :=
    hraw.integral_prod_right'
  have hgrowth : Continuous (fun z : ℝ × ℝ =>
      weightedMovingHeatGrowth eta c (tau - z.1)) := by
    dsimp only [weightedMovingHeatGrowth]
    fun_prop
  have hprod := hgrowth.stronglyMeasurable.mul hint
  exact hprod
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Uniformly bounded measurable forcing on an ambient window already makes
the full candidate continuous.  Equality with that candidate transfers the
continuity to the physical weighted state. -/
theorem weightedPopulation_continuousOn_of_candidate_window_uniform_forcing
    {eta c L R a r K : ℝ}
    (hLa : L < a) (har : a ≤ r) (hrR : r < R)
    {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {F : ℝ → WholeLineRealL2}
    (hK : 0 ≤ K)
    (hFbound : ∀ q ∈ Set.Icc L R, ‖F q‖ ≤ K)
    (hhist : ∀ t : ℝ, AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (t - q) (F q))
      (volume.restrict (Set.uIoc L R)))
    (hactual : ∀ s ∈ Set.Icc a r,
      wholeLineRealL2Total (weightedPopulation eta u U s) =
        weightedMovingHeatFullGeneratorCandidate eta c a
          (wholeLineRealL2Total
            (weightedPopulation eta u U a)) F s) :
    ContinuousOn
      (fun s => wholeLineRealL2Total
        (weightedPopulation eta u U s))
      (Set.Icc a r) := by
  have hcandidate : ContinuousOn
      (weightedMovingHeatFullGeneratorCandidate eta c a
        (wholeLineRealL2Total
          (weightedPopulation eta u U a)) F)
      (Set.Icc a r) :=
    weightedMovingHeatFullGeneratorCandidate_continuousOn_of_uniform_norm_bound
      (eta := eta) (c := c) hLa har hrR _ hK hFbound hhist
  exact hcandidate.congr hactual
/-- Equality with a full-generator candidate driven by a continuous forcing
makes the actual weighted state continuous on the restart window. -/
theorem weightedPopulation_continuousOn_of_candidate_window_continuous_forcing
    {eta c a r : ℝ} (har : a ≤ r)
    {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {F : ℝ → WholeLineRealL2}
    (hFcont : Continuous F)
    (hactual : ∀ s ∈ Set.Icc a r,
      wholeLineRealL2Total (weightedPopulation eta u U s) =
        weightedMovingHeatFullGeneratorCandidate eta c a
          (wholeLineRealL2Total
            (weightedPopulation eta u U a)) F s) :
    ContinuousOn
      (fun s => wholeLineRealL2Total
        (weightedPopulation eta u U s))
      (Set.Icc a r) := by
  let L : ℝ := a - 1
  let R : ℝ := r + 1
  have hLa : L < a := by dsimp only [L]; linarith
  have hrR : r < R := by dsimp only [R]; linarith
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hFcont.continuousOn.norm
  let K : ℝ := max B 0
  have hK : 0 ≤ K := le_max_right _ _
  have hFbound : ∀ q ∈ Set.Icc L R, ‖F q‖ ≤ K := by
    intro q hq
    exact (hB (Set.mem_image_of_mem _ hq)).trans (le_max_left _ _)
  have hhist : ∀ t : ℝ, AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (t - q) (F q))
      (volume.restrict (Set.uIoc L R)) := by
    intro t
    exact
      (weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable
        (eta := eta) (c := c) (tau := t) hFcont).mono_measure
          Measure.restrict_le_self
  exact weightedPopulation_continuousOn_of_candidate_window_uniform_forcing
    hLa har hrR hK hFbound hhist hactual
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- A uniform error bound on a fresh Duhamel interval passes unchanged to
its normalized average. -/
theorem weightedMovingHeatL2_freshDuhamel_slope_norm_sub_le
    {eta c t h E : ℝ} (hh : 0 < h)
    {F : ℝ → WholeLineRealL2}
    (hhist : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t + h - q) (F q))
      volume t (t + h))
    (hpoint : ∀ q ∈ Set.Icc t (t + h),
      ‖weightedMovingHeatL2Semigroup eta c (t + h - q) (F q) - F t‖ ≤ E) :
    ‖h⁻¹ • (∫ q in t..t + h,
        weightedMovingHeatL2Semigroup eta c (t + h - q) (F q)) - F t‖ ≤ E := by
  let G : ℝ → WholeLineRealL2 := fun q =>
    weightedMovingHeatL2Semigroup eta c (t + h - q) (F q)
  have hhistG : IntervalIntegrable G volume t (t + h) := by
    simpa only [G] using hhist
  have hconst : IntervalIntegrable (fun _ : ℝ => F t) volume t (t + h) :=
    intervalIntegrable_const
  have hsub : IntervalIntegrable (fun q => G q - F t) volume t (t + h) :=
    hhistG.sub hconst
  have heq :
      h⁻¹ • (∫ q in t..t + h, G q) - F t =
        h⁻¹ • (∫ q in t..t + h, G q - F t) := by
    rw [intervalIntegral.integral_sub hhistG hconst,
      intervalIntegral.integral_const]
    simp only [add_sub_cancel_left, smul_sub, smul_smul,
      inv_mul_cancel₀ hh.ne', one_smul]
  rw [show (fun q => weightedMovingHeatL2Semigroup eta c
      (t + h - q) (F q)) = G from rfl, heq, norm_smul]
  have hint := intervalIntegral_norm_le_const_mul_sub
    (a := t) (b := t + h) (C := E)
    (le_add_of_nonneg_right hh.le)
    (G := fun q => G q - F t) (by
      intro q hq
      exact hpoint q hq)
  have hint' : ‖∫ q in t..t + h, G q - F t‖ ≤ E * h := by
    simpa only [add_sub_cancel_left] using hint
  calc
    ‖h⁻¹‖ * ‖∫ q in t..t + h, G q - F t‖ ≤
        ‖h⁻¹‖ * (E * h) := by
      exact mul_le_mul_of_nonneg_left hint' (norm_nonneg _)
    _ = E := by
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos hh]
      field_simp [hh.ne']
/-- On every sufficiently short positive interval, the complete fresh heat
history is uniformly close to the current forcing value. -/
theorem weightedMovingHeatL2_freshDuhamel_eventually_uniform
    {eta c t : ℝ} {F : ℝ → WholeLineRealL2}
    (hF : ContinuousAt F t) (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ q ∈ Set.Icc t (t + h),
        ‖weightedMovingHeatL2Semigroup eta c (t + h - q) (F q) - F t‖ < eps := by
  let M : ℝ := Real.exp (|eta ^ 2 - c * eta|)
  have hM : 0 < M := by dsimp only [M]; positivity
  have hMone : 1 ≤ M := by
    dsimp only [M]
    simpa only [Real.exp_zero] using
      (Real.exp_le_exp.mpr (abs_nonneg (eta ^ 2 - c * eta)))
  have hFeps : 0 < eps / (2 * M) := by positivity
  have hFnear : {q : ℝ | dist (F q) (F t) < eps / (2 * M)} ∈ 𝓝 t :=
    (Metric.tendsto_nhds.1 hF) _ hFeps
  obtain ⟨dF, hdF, hballF⟩ := Metric.mem_nhds_iff.mp hFnear
  have hSzero := weightedMovingHeatL2Semigroup_tendsto_zero eta c (F t)
  have hSnear : {r : ℝ |
      dist (weightedMovingHeatL2Semigroup eta c r (F t)) (F t) < eps / 2} ∈
      nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    (Metric.tendsto_nhds.1 hSzero) _ (half_pos heps)
  obtain ⟨dS, hdS, hballS⟩ := Metric.mem_nhdsWithin_iff.mp hSnear
  let d : ℝ := min (min dF dS) 1
  have hd : 0 < d := by dsimp only [d]; positivity
  have hsmall : Set.Iio d ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hd
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds hsmall] with h hh hhd
  intro q hq
  have hhpos : 0 < h := hh
  have hqdist : dist q t < dF := by
    have hqt : 0 ≤ q - t := sub_nonneg.mpr hq.1
    have hqt_le : q - t ≤ h := by linarith [hq.2]
    rw [Real.dist_eq, abs_of_nonneg hqt]
    exact hqt_le.trans_lt (hhd.trans_le (by
      dsimp only [d]
      exact min_le_left _ _ |>.trans (min_le_left _ _)))
  have hFqt : ‖F q - F t‖ < eps / (2 * M) := by
    have := hballF (Metric.mem_ball.mpr hqdist)
    simpa only [mem_ofPred_eq, dist_eq_norm] using this
  let lag : ℝ := t + h - q
  have hlag0 : 0 ≤ lag := by dsimp only [lag]; linarith [hq.2]
  have hlagh : lag ≤ h := by dsimp only [lag]; linarith [hq.1]
  have hlag1 : lag ≤ 1 := hlagh.trans (hhd.le.trans (by
    dsimp only [d]
    exact min_le_right _ _))
  have hmap :
      ‖weightedMovingHeatL2Semigroup eta c lag (F q - F t)‖ < eps / 2 := by
    have hop := weightedMovingHeatL2Semigroup_norm_apply_le_on_lag_window
      (eta := eta) (c := c) (H := (1 : ℝ)) ⟨hlag0, hlag1⟩ (F q - F t)
    have hMdef : Real.exp (|eta ^ 2 - c * eta| * (1 : ℝ)) = M := by
      simp only [mul_one, M]
    rw [hMdef] at hop
    calc
      ‖weightedMovingHeatL2Semigroup eta c lag (F q - F t)‖ ≤
          M * ‖F q - F t‖ := hop
      _ < M * (eps / (2 * M)) := mul_lt_mul_of_pos_left hFqt hM
      _ = eps / 2 := by field_simp [hM.ne']
  by_cases hlagpos : 0 < lag
  · have hlagdS : dist lag (0 : ℝ) < dS := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hlagpos]
      exact hlagh.trans_lt (hhd.trans_le (by
        dsimp only [d]
        exact min_le_left _ _ |>.trans (min_le_right _ _)))
    have hSft :
        ‖weightedMovingHeatL2Semigroup eta c lag (F t) - F t‖ < eps / 2 := by
      have := hballS ⟨Metric.mem_ball.mpr hlagdS, hlagpos⟩
      simpa only [mem_ofPred_eq, dist_eq_norm] using this
    have hdecomp :
        weightedMovingHeatL2Semigroup eta c lag (F q) - F t =
          weightedMovingHeatL2Semigroup eta c lag (F q - F t) +
            (weightedMovingHeatL2Semigroup eta c lag (F t) - F t) := by
      rw [map_sub]
      abel
    rw [hdecomp]
    exact (norm_add_le _ _).trans_lt (add_lt_add hmap hSft) |>.trans_eq (by ring)
  · have hlagzero : lag = 0 := le_antisymm (le_of_not_gt hlagpos) hlag0
    change
      ‖weightedMovingHeatL2Semigroup eta c lag (F q) - F t‖ < eps
    rw [hlagzero, weightedMovingHeatL2Semigroup_zero,
      _root_.one_apply_eq_self]
    exact hFqt.trans (by
      rw [div_lt_iff₀ (mul_pos (by norm_num) hM)]
      nlinarith)
/-- The normalized fresh Duhamel interval converges strongly to the current
forcing value.  Integrability is kept explicit because it is supplied by
the natural bounded forcing history in applications. -/
theorem weightedMovingHeatL2_freshDuhamel_slope_tendsto
    {eta c t : ℝ} {F : ℝ → WholeLineRealL2}
    (hF : ContinuousAt F t)
    (hhist : ∀ h, 0 < h → IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t + h - q) (F q))
      volume t (t + h)) :
    Tendsto (fun h : ℝ => h⁻¹ • (∫ q in t..t + h,
      weightedMovingHeatL2Semigroup eta c (t + h - q) (F q)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (F t)) := by
  rw [Metric.tendsto_nhds]
  intro eps heps
  filter_upwards [self_mem_nhdsWithin,
    weightedMovingHeatL2_freshDuhamel_eventually_uniform hF (eps / 2)
      (half_pos heps)]
      with h hh hpoint
  rw [dist_eq_norm]
  exact (weightedMovingHeatL2_freshDuhamel_slope_norm_sub_le hh
    (hhist h hh) (fun q hq => (hpoint q hq).le)).trans_lt (half_lt_self heps)
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- Once the generator pairing has the integration-by-parts form, continuity
of the state, first derivative, and forcing gives continuity of the scalar
pairing needed by the right-derivative fencing argument. -/
theorem wholeLineRealL2_inner_generator_add_forcing_continuousAt
    {Z X A F : ℝ → WholeLineRealL2} {k q : ℝ}
    (hZ : ContinuousAt Z q) (hX : ContinuousAt X q)
    (hF : ContinuousAt F q)
    (henergy : ∀ᶠ s in nhds q,
      ⟪Z s, A s⟫ = -‖X s‖ ^ 2 + k * ‖Z s‖ ^ 2) :
    ContinuousAt (fun s => ⟪Z s, A s + F s⟫) q := by
  let R : ℝ → ℝ := fun s =>
    -‖X s‖ ^ 2 + k * ‖Z s‖ ^ 2 + ⟪Z s, F s⟫
  have hR : ContinuousAt R q := by
    dsimp only [R]
    fun_prop
  apply hR.congr_of_eventuallyEq
  filter_upwards [henergy] with s hs
  rw [inner_add_right, hs]
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Positive-time generator regularizations form a strongly continuous
orbit.  The proof factors a neighborhood of `h` through one fixed positive
generator step and the strongly continuous heat orbit. -/
theorem weightedMovingHeatL2Generator_orbit_continuousAt_of_pos
    {eta c h : ℝ} (hh : 0 < h) (Z : WholeLineRealL2) :
    ContinuousAt (fun q => weightedMovingHeatL2Generator eta c q Z) h := by
  let r : ℝ := h / 2
  let A : WholeLineRealL2 →L[ℝ] WholeLineRealL2 :=
    weightedMovingHeatL2Generator eta c r
  have hr : 0 < r := by dsimp only [r]; linarith
  have hshift : ContinuousAt (fun q : ℝ => q - r) h :=
    continuousAt_id.sub continuousAt_const
  have hlag : h - r = r := by dsimp only [r]; ring
  have hS : ContinuousAt
      (fun q => weightedMovingHeatL2Semigroup eta c (q - r) Z) h := by
    have horbit :=
      (weightedMovingHeatL2Semigroup_orbit_hasDerivAt
        (eta := eta) (c := c) hr Z).continuousAt
    have hshift' := hshift
    change Tendsto (fun q : ℝ => q - r) (𝓝 h) (𝓝 (h - r)) at hshift'
    rw [hlag] at hshift'
    have hc := Filter.Tendsto.comp horbit hshift'
    change Tendsto
      (fun q => weightedMovingHeatL2Semigroup eta c (q - r) Z)
      (𝓝 h) (𝓝 (weightedMovingHeatL2Semigroup eta c r Z)) at hc
    change Tendsto
      (fun q => weightedMovingHeatL2Semigroup eta c (q - r) Z)
      (𝓝 h) (𝓝 (weightedMovingHeatL2Semigroup eta c (h - r) Z))
    rw [hlag]
    exact hc
  have hfixed : ContinuousAt
      (fun q => A (weightedMovingHeatL2Semigroup eta c (q - r) Z)) h :=
    A.continuous.continuousAt.comp hS
  have hevent : ∀ᶠ q : ℝ in 𝓝 h, r < q := Ioi_mem_nhds (by
    dsimp only [r]
    linarith)
  have heq : (fun q => A
      (weightedMovingHeatL2Semigroup eta c (q - r) Z)) =ᶠ[𝓝 h]
      fun q => weightedMovingHeatL2Generator eta c q Z := by
    filter_upwards [hevent] with q hq
    have hqr : 0 ≤ q - r := sub_nonneg.mpr hq.le
    have hcomp := weightedMovingHeatL2Generator_comp_semigroup_add
      (eta := eta) (c := c) hr hqr
    have happ := DFunLike.congr_fun hcomp Z
    dsimp only [A]
    simpa only [ContinuousLinearMap.comp_apply,
      show r + (q - r) = q by ring] using happ
  exact hfixed.congr_of_eventuallyEq heq.symm
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Subtract an `L²` forcing representative from the total material
derivative and use the pointwise PDE to identify the remaining summand. -/
theorem wholeLineRealL2_spatialGenerator_coe_ae_of_total_and_forcing
    {A F : WholeLineRealL2} {Wt G Q : ℝ → ℝ}
    (htotal : ((((A + F : WholeLineRealL2) : ℝ → ℝ)) =ᵐ[volume] Wt))
    (hforcing : (((F : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] Q))
    (hpde : ∀ x, Wt x = G x + Q x) :
    (((A : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] G) := by
  filter_upwards [Lp.coeFn_add A F, htotal, hforcing] with x hadd htot hF
  rw [hadd] at htot
  simp only [Pi.add_apply] at htot
  rw [hF, hpde x] at htot
  linarith
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Filter form of the positive-generator convergence.  The proof applies
the sequence theorem after discarding a finite prefix of an arbitrary
sequence converging within the positive half-line. -/
theorem weightedMovingHeatL2Generator_fullGeneratorCandidate_tendsto
    {eta c a t theta H K : ℝ}
    (hat : a < t) (htheta : 0 < theta)
    (hH : 0 ≤ H) (hK : 0 ≤ K)
    {F : ℝ → WholeLineRealL2} {Z₀ : WholeLineRealL2}
    (hFbound : ∀ s ∈ Set.Icc a t, ‖F s‖ ≤ K)
    (hFholder : ∀ s ∈ Set.Icc a t, ∀ q ∈ Set.Icc a t,
      ‖F s - F q‖ ≤ H * |s - q| ^ theta)
    (hhist : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t - q) (F q))
      volume a t)
    (hbase_meas : AEStronglyMeasurable
      (fun r => weightedMovingHeatL2Generator eta c r (F (t - r)))
      (volume.restrict (Set.Ioc (0 : ℝ) (t - a))))
    (hshift_meas : ∀ e, 0 < e → e ≤ t - a →
      AEStronglyMeasurable
        (fun r => weightedMovingHeatL2Generator eta c r
          (F (t + e - r)))
        (volume.restrict (Set.Icc e (t - a + e)))) :
    Tendsto
      (fun e : ℝ => weightedMovingHeatL2Generator eta c e
        (weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F t))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (weightedMovingHeatFullGeneratorValue eta c a t Z₀ F)) := by
  rw [tendsto_iff_seq_tendsto]
  intro e he
  have heparts := tendsto_nhdsWithin_iff.mp he
  have he0 : Tendsto e atTop (nhds 0) := heparts.1
  have hepos : ∀ᶠ n in atTop, 0 < e n := by
    simpa only [Set.mem_Ioi] using heparts.2
  have heh : ∀ᶠ n in atTop, e n ≤ t - a := by
    have hnhds : Set.Iio (t - a) ∈ nhds (0 : ℝ) :=
      Iio_mem_nhds (sub_pos.mpr hat)
    exact (he0.eventually hnhds).mono fun n hn => hn.le
  rcases (eventually_atTop.1 (hepos.and heh)) with ⟨N, hN⟩
  let eN : ℕ → ℝ := fun n => e (n + N)
  have heNpos : ∀ n, 0 < eN n := by
    intro n
    exact (hN (n + N) (Nat.le_add_left N n)).1
  have heNh : ∀ n, eN n ≤ t - a := by
    intro n
    exact (hN (n + N) (Nat.le_add_left N n)).2
  have heN0 : Tendsto eN atTop (nhds 0) := by
    exact he0.comp (tendsto_add_atTop_nat N)
  have hseq :=
    weightedMovingHeatL2Generator_fullGeneratorCandidate_tendsto_sequence
      (F := F) (Z₀ := Z₀) (eps := eN)
      hat htheta hH hK hFbound hFholder hhist hbase_meas
      heNpos heNh heN0 (fun n => hshift_meas (eN n) (heNpos n) (heNh n))
  let g : ℕ → WholeLineRealL2 := fun n =>
    weightedMovingHeatL2Generator eta c (e n)
      (weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F t)
  have hgN : Tendsto (fun n => g (n + N)) atTop
      (nhds (weightedMovingHeatFullGeneratorValue eta c a t Z₀ F)) := by
    simpa only [g, eN] using hseq
  have hg : Tendsto g atTop
      (nhds (weightedMovingHeatFullGeneratorValue eta c a t Z₀ F)) :=
    (tendsto_add_atTop_iff_nat N).mp hgN
  exact hg
/-- The full mild candidate belongs to the right generator domain, with the
explicit generator value above. -/
theorem weightedMovingHeatL2Semigroup_fullGeneratorCandidate_hasDerivWithinAt_zero
    {eta c a t theta H K : ℝ}
    (hat : a < t) (htheta : 0 < theta)
    (hH : 0 ≤ H) (hK : 0 ≤ K)
    {F : ℝ → WholeLineRealL2} {Z₀ : WholeLineRealL2}
    (hFbound : ∀ s ∈ Set.Icc a t, ‖F s‖ ≤ K)
    (hFholder : ∀ s ∈ Set.Icc a t, ∀ q ∈ Set.Icc a t,
      ‖F s - F q‖ ≤ H * |s - q| ^ theta)
    (hhist : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t - q) (F q))
      volume a t)
    (hbase_meas : AEStronglyMeasurable
      (fun r => weightedMovingHeatL2Generator eta c r (F (t - r)))
      (volume.restrict (Set.Ioc (0 : ℝ) (t - a))))
    (hshift_meas : ∀ e, 0 < e → e ≤ t - a →
      AEStronglyMeasurable
        (fun r => weightedMovingHeatL2Generator eta c r
          (F (t + e - r)))
        (volume.restrict (Set.Icc e (t - a + e)))) :
    HasDerivWithinAt
      (fun e : ℝ => weightedMovingHeatL2Semigroup eta c e
        (weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F t))
      (weightedMovingHeatFullGeneratorValue eta c a t Z₀ F)
      (Set.Ici 0) 0 := by
  apply weightedMovingHeatL2Semigroup_hasDerivWithinAt_zero_of_generator_tendsto
  exact weightedMovingHeatL2Generator_fullGeneratorCandidate_tendsto
    hat htheta hH hK hFbound hFholder hhist hbase_meas hshift_meas
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Any concrete function represented almost everywhere by an element of
`WholeLineRealL2` has an integrable square. -/
theorem integrable_sq_of_wholeLineRealL2_ae_eq
    (Z : WholeLineRealL2) {w : ℝ → ℝ}
    (hrep : ((Z : ℝ → ℝ) =ᵐ[volume] w)) :
    Integrable (fun x : ℝ => w x ^ 2) volume := by
  have hZsq : Integrable (fun x : ℝ => Z x ^ 2) volume :=
    (memLp_two_iff_integrable_sq (Lp.memLp Z).1).1 (Lp.memLp Z)
  refine hZsq.congr ?_
  filter_upwards [hrep] with x hx
  exact congrArg (fun z : ℝ => z ^ 2) hx
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A right strong derivative is identified pointwise along any positive
increment sequence tending to zero. -/
theorem wholeLineRealL2Total_hasDerivWithinAt_coe_ae_of_pointwise_along
    {phi phi_t : ℝ → ℝ → ℝ} {t : ℝ} {V : WholeLineRealL2}
    {eps : ℕ → ℝ}
    (heps_pos : ∀ n, 0 < eps n)
    (heps : Tendsto eps atTop (𝓝 0))
    (hphi_meas : ∀ n : ℕ,
      AEStronglyMeasurable (phi (t + eps n)) volume)
    (hphi_sq : ∀ n : ℕ, Integrable (fun x : ℝ =>
      phi (t + eps n) x ^ 2) volume)
    (hphi0_meas : AEStronglyMeasurable (phi t) volume)
    (hphi0_sq : Integrable (fun x : ℝ => phi t x ^ 2) volume)
    (hright : HasDerivWithinAt
      (fun s => wholeLineRealL2Total (phi s)) V (Set.Ici t) t)
    (hpoint : ∀ x, HasDerivAt (fun s => phi s x) (phi_t t x) t) :
    ((V : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] phi_t t := by
  let Q : ℕ → WholeLineRealL2 := fun n =>
    (eps n)⁻¹ •
      (wholeLineRealL2Total (phi (t + eps n)) -
        wholeLineRealL2Total (phi t))
  let q : ℕ → ℝ → ℝ := fun n x =>
    (eps n)⁻¹ * (phi (t + eps n) x - phi t x)
  have hQ : Tendsto Q atTop (𝓝 V) := by
    simpa only [Q] using
      hasDerivWithinAt_Ici_forwardSlope_sequence hright heps_pos heps
  have hrep : ∀ n, ((Q n : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] q n := by
    intro n
    have hplus := wholeLineRealL2Total_coe_ae
      (phi (t + eps n)) (hphi_meas n) (hphi_sq n)
    have hzero := wholeLineRealL2Total_coe_ae
      (phi t) hphi0_meas hphi0_sq
    filter_upwards [Lp.coeFn_sub
        (wholeLineRealL2Total (phi (t + eps n)))
        (wholeLineRealL2Total (phi t)),
      Lp.coeFn_smul (eps n)⁻¹
        (wholeLineRealL2Total (phi (t + eps n)) -
          wholeLineRealL2Total (phi t)),
      hplus, hzero] with x hsub hsmul hplusx hzerox
    dsimp only [Q, q]
    rw [hsmul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hplusx, hzerox]
  have hq : ∀ x, Tendsto (fun n => q n x) atTop (𝓝 (phi_t t x)) := by
    intro x
    have hslope := (hpoint x).tendsto_slope_zero_right
    have hepsWithin : Tendsto eps atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨heps, ?_⟩
      exact Eventually.of_forall fun n => heps_pos n
    have hcomp := hslope.comp hepsWithin
    exact hcomp
  exact wholeLineRealL2_limit_coe_ae_of_pointwise hQ hrep hq
/-- Window-local form: all representatives used to identify a right
derivative lie in the supplied closed right window. -/
theorem wholeLineRealL2Total_hasDerivWithinAt_coe_ae_of_pointwise_window
    {phi phi_t : ℝ → ℝ → ℝ} {t r : ℝ} {V : WholeLineRealL2}
    (htr : t < r)
    (hphi_meas : ∀ s ∈ Set.Icc t r,
      AEStronglyMeasurable (phi s) volume)
    (hphi_sq : ∀ s ∈ Set.Icc t r,
      Integrable (fun x : ℝ => phi s x ^ 2) volume)
    (hright : HasDerivWithinAt
      (fun s => wholeLineRealL2Total (phi s)) V (Set.Ici t) t)
    (hpoint : ∀ x, HasDerivAt (fun s => phi s x) (phi_t t x) t) :
    ((V : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] phi_t t := by
  let eps : ℕ → ℝ := fun n =>
    (r - t) * (((n + 1 : ℕ) : ℝ)⁻¹)
  have heps_pos : ∀ n, 0 < eps n := by
    intro n
    dsimp only [eps]
    exact mul_pos (sub_pos.mpr htr) (inv_pos.mpr (by positivity))
  have hinv : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹))
      atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
  have heps : Tendsto eps atTop (𝓝 0) := by
    simpa only [eps, mul_zero] using hinv.const_mul (r - t)
  have heps_le : ∀ n, eps n ≤ r - t := by
    intro n
    have hden : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      norm_num
    have hile : (((n + 1 : ℕ) : ℝ)⁻¹) ≤ 1 :=
      inv_le_one_of_one_le₀ hden
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hile (sub_nonneg.mpr htr.le)
  apply wholeLineRealL2Total_hasDerivWithinAt_coe_ae_of_pointwise_along
    heps_pos heps
  · intro n
    exact hphi_meas _ ⟨by linarith [heps_pos n], by linarith [heps_le n]⟩
  · intro n
    exact hphi_sq _ ⟨by linarith [heps_pos n], by linarith [heps_le n]⟩
  · exact hphi_meas t ⟨le_rfl, htr.le⟩
  · exact hphi_sq t ⟨le_rfl, htr.le⟩
  · exact hright
  · exact hpoint
/-- Classical window-local specialization: the exact semigroup-generator
summand is the conjugated spatial generator. -/
theorem weightedFullGenerator_coe_ae_spatialGenerator_of_rightDerivative_window
    (p : CMParams) {T eta c t r : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    {A F : WholeLineRealL2}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (htr : t < r)
    (hTW : IsTravelingWave p c U V)
    (hu : ∀ x, 0 ≤ coMovingPath c u t x)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V)
    (hW_meas : ∀ s ∈ Set.Icc t r, AEStronglyMeasurable
      (weightedPopulation eta (coMovingPath c u) U s) volume)
    (hW_sq : ∀ s ∈ Set.Icc t r, Integrable (fun x : ℝ =>
      weightedPopulation eta (coMovingPath c u) U s x ^ 2) volume)
    (hright : HasDerivWithinAt
      (fun s => wholeLineRealL2Total
        (weightedPopulation eta (coMovingPath c u) U s))
      (A + F) (Set.Ici t) t)
    (hpoint : ∀ x, HasDerivAt
      (fun s => weightedPopulation eta (coMovingPath c u) U s x)
      (weightedPopulationT eta
        (coMovingMaterialTime c u) t x) t)
    (hFrep : (((F : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V t)) :
    (((A : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun x =>
        weightedPopulationXX eta (coMovingPath c u) U t x +
          (c - 2 * eta) *
            weightedPopulationX eta (coMovingPath c u) U t x +
          (eta ^ 2 - c * eta) *
            weightedPopulation eta (coMovingPath c u) U t x) := by
  have htotal : ((((A + F : WholeLineRealL2) : ℝ → ℝ)) =ᵐ[volume]
      weightedPopulationT eta
        (coMovingMaterialTime c u) t) :=
    wholeLineRealL2Total_hasDerivWithinAt_coe_ae_of_pointwise_window
      htr hW_meas hW_sq hright hpoint
  apply wholeLineRealL2_spatialGenerator_coe_ae_of_total_and_forcing
    htotal hFrep
  intro x
  exact weightedPopulationT_eq_spatialGenerator_add_generatorForcing
    p hsol ht0 htT hTW (hu x) hu1 hv2 hU1 hV2
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The exact-weight full mild candidate satisfies the usual semigroup
restart identity.  The two terminal heat histories are the only explicit
Bochner-integrability hypotheses. -/
theorem weightedMovingHeatFullGeneratorCandidate_restart
    {eta c a t h : ℝ} (hat : a ≤ t) (hh : 0 ≤ h)
    {F : ℝ → WholeLineRealL2} {Z₀ : WholeLineRealL2}
    (hhist_t : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t - q) (F q))
      volume a t)
    (hhist_th : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t + h - q) (F q))
      volume a (t + h)) :
    weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F (t + h) =
      weightedMovingHeatL2Semigroup eta c h
          (weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F t) +
        ∫ q in t..t + h,
          weightedMovingHeatL2Semigroup eta c (t + h - q) (F q) := by
  let G : ℝ → WholeLineRealL2 := fun q =>
    weightedMovingHeatL2Semigroup eta c (t + h - q) (F q)
  let H : ℝ → WholeLineRealL2 := fun q =>
    weightedMovingHeatL2Semigroup eta c (t - q) (F q)
  have hatth : a ≤ t + h := by linarith
  have htth : t ≤ t + h := by linarith
  have hGold : IntervalIntegrable G volume a t := by
    apply hhist_th.mono_set
    rw [Set.uIcc_of_le hatth, Set.uIcc_of_le hat]
    exact Set.Icc_subset_Icc_right htth
  have hGrecent : IntervalIntegrable G volume t (t + h) := by
    apply hhist_th.mono_set
    rw [Set.uIcc_of_le hatth, Set.uIcc_of_le htth]
    exact Set.Icc_subset_Icc_left hat
  have hcommute :
      weightedMovingHeatL2Semigroup eta c h
          (∫ q in a..t, H q) =
        ∫ q in a..t,
          weightedMovingHeatL2Semigroup eta c h (H q) := by
    simpa only [H] using
      ((weightedMovingHeatL2Semigroup eta c h).intervalIntegral_comp_comm
        hhist_t).symm
  have hold :
      weightedMovingHeatL2Semigroup eta c h
          (∫ q in a..t, H q) = ∫ q in a..t, G q := by
    rw [hcommute]
    apply intervalIntegral.integral_congr
    intro q hq
    rw [Set.uIcc_of_le hat] at hq
    have hadd := weightedMovingHeatL2Semigroup_add
      (eta := eta) (c := c) hh (sub_nonneg.mpr hq.2)
    have happ := congrArg
      (fun L : WholeLineRealL2 →L[ℝ] WholeLineRealL2 => L (F q)) hadd
    simpa only [ContinuousLinearMap.comp_apply, H, G,
      show h + (t - q) = t + h - q by ring] using happ
  have hhom :
      weightedMovingHeatL2Semigroup eta c h
          (weightedMovingHeatL2Semigroup eta c (t - a) Z₀) =
        weightedMovingHeatL2Semigroup eta c (t + h - a) Z₀ := by
    have hadd := weightedMovingHeatL2Semigroup_add
      (eta := eta) (c := c) hh (sub_nonneg.mpr hat)
    have happ := congrArg
      (fun L : WholeLineRealL2 →L[ℝ] WholeLineRealL2 => L Z₀) hadd
    simpa only [ContinuousLinearMap.comp_apply,
      show h + (t - a) = t + h - a by ring] using happ
  unfold weightedMovingHeatFullGeneratorCandidate
  rw [map_add, hhom]
  change
    weightedMovingHeatL2Semigroup eta c (t + h - a) Z₀ +
        ∫ q in a..t + h, G q =
      weightedMovingHeatL2Semigroup eta c (t + h - a) Z₀ +
        weightedMovingHeatL2Semigroup eta c h (∫ q in a..t, H q) +
          ∫ q in t..t + h, G q
  rw [hold, ← intervalIntegral.integral_add_adjacent_intervals hGold hGrecent]
  abel
/-- The fresh Duhamel history has right derivative equal to the current
forcing value. -/
theorem weightedMovingHeatL2_freshDuhamel_hasDerivWithinAt_zero
    {eta c t : ℝ} {F : ℝ → WholeLineRealL2}
    (hF : ContinuousAt F t)
    (hhist : ∀ h, 0 < h → IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t + h - q) (F q))
      volume t (t + h)) :
    HasDerivWithinAt
      (fun h : ℝ => ∫ q in t..t + h,
        weightedMovingHeatL2Semigroup eta c (t + h - q) (F q))
      (F t) (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext h
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    constructor
    · rintro ⟨hh, hne⟩
      exact lt_of_le_of_ne hh (Ne.symm hne)
    · intro hh
      exact ⟨hh.le, ne_of_gt hh⟩
  rw [hset]
  have htend := weightedMovingHeatL2_freshDuhamel_slope_tendsto hF hhist
  apply htend.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [slope_def_module]
  simp only [add_zero, intervalIntegral.integral_same, sub_zero]
/-- A full exact-weight mild restart has the canonical right derivative:
the generator value of its current state plus the current forcing. -/
theorem weightedMovingHeatFullGeneratorCandidate_hasDerivWithinAt_right
    {eta c a t theta H K : ℝ}
    (hat : a < t) (htheta : 0 < theta)
    (hH : 0 ≤ H) (hK : 0 ≤ K)
    {F : ℝ → WholeLineRealL2} {Z₀ : WholeLineRealL2}
    (hFbound : ∀ s ∈ Set.Icc a t, ‖F s‖ ≤ K)
    (hFholder : ∀ s ∈ Set.Icc a t, ∀ q ∈ Set.Icc a t,
      ‖F s - F q‖ ≤ H * |s - q| ^ theta)
    (hhist_t : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t - q) (F q))
      volume a t)
    (hbase_meas : AEStronglyMeasurable
      (fun r => weightedMovingHeatL2Generator eta c r (F (t - r)))
      (volume.restrict (Set.Ioc (0 : ℝ) (t - a))))
    (hshift_meas : ∀ e, 0 < e → e ≤ t - a →
      AEStronglyMeasurable
        (fun r => weightedMovingHeatL2Generator eta c r
          (F (t + e - r)))
        (volume.restrict (Set.Icc e (t - a + e))))
    (hF : ContinuousAt F t)
    (hhist_full : ∀ h, 0 < h → IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t + h - q) (F q))
      volume a (t + h)) :
    HasDerivWithinAt
      (weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F)
      (weightedMovingHeatFullGeneratorValue eta c a t Z₀ F + F t)
      (Set.Ici t) t := by
  let C : ℝ → WholeLineRealL2 :=
    weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F
  let Fresh : ℝ → WholeLineRealL2 := fun h =>
    ∫ q in t..t + h,
      weightedMovingHeatL2Semigroup eta c (t + h - q) (F q)
  have hsem :=
    weightedMovingHeatL2Semigroup_fullGeneratorCandidate_hasDerivWithinAt_zero
      (F := F) (Z₀ := Z₀) hat htheta hH hK hFbound hFholder
      hhist_t hbase_meas hshift_meas
  have hhist_fresh : ∀ h, 0 < h → IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t + h - q) (F q))
      volume t (t + h) := by
    intro h hh
    apply (hhist_full h hh).mono_set
    rw [Set.uIcc_of_le (by linarith [hat] : a ≤ t + h),
      Set.uIcc_of_le (by linarith : t ≤ t + h)]
    exact Set.Icc_subset_Icc_left hat.le
  have hfresh : HasDerivWithinAt Fresh (F t) (Set.Ici 0) 0 := by
    exact weightedMovingHeatL2_freshDuhamel_hasDerivWithinAt_zero hF hhist_fresh
  have hsum : HasDerivWithinAt
      (fun h : ℝ =>
        weightedMovingHeatL2Semigroup eta c h (C t) + Fresh h)
      (weightedMovingHeatFullGeneratorValue eta c a t Z₀ F + F t)
      (Set.Ici 0) 0 := hsem.add hfresh
  have hshift : HasDerivWithinAt (fun h : ℝ => C (t + h))
      (weightedMovingHeatFullGeneratorValue eta c a t Z₀ F + F t)
      (Set.Ici 0) 0 := by
    apply hsum.congr
    · intro h hh
      change 0 ≤ h at hh
      rcases hh.eq_or_lt with rfl | hh
      · simp only [Fresh, add_zero, intervalIntegral.integral_same,
          add_zero, weightedMovingHeatL2Semigroup_zero,
          _root_.one_apply_eq_self]
      · exact weightedMovingHeatFullGeneratorCandidate_restart
          (F := F) (Z₀ := Z₀) hat.le hh.le hhist_t
          (hhist_full h hh)
    · simp only [Fresh, add_zero, intervalIntegral.integral_same,
        add_zero, weightedMovingHeatL2Semigroup_zero,
        _root_.one_apply_eq_self]
  have hsub : HasDerivWithinAt (fun r : ℝ => r - t) 1 (Set.Ici t) t :=
    ((hasDerivAt_id t).sub_const t).hasDerivWithinAt
  have hmaps : MapsTo (fun r : ℝ => r - t) (Set.Ici t) (Set.Ici 0) := by
    intro r hr
    change t ≤ r at hr
    exact sub_nonneg.mpr hr
  have hcomp := hshift.scomp_of_eq t hsub hmaps (by ring)
  have heq :
      ((fun h : ℝ => C (t + h)) ∘ fun r : ℝ => r - t) = C := by
    funext r
    simp only [Function.comp_apply]
    congr 1
    ring
  rw [heq] at hcomp
  simpa only [one_smul, C] using hcomp
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- An `L²` representative of the conjugated spatial generator supplies the
`W * Wxx` integrability input used by the weighted energy identity. -/
theorem weightedPopulation_mul_second_integrable_of_generator_representation
    {eta c t : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {A : WholeLineRealL2}
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hU2 : ContDiff ℝ 2 U)
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |coMovingPath c u t x - U x| ^ 2))
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2))
    (hArep : (((A : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun x =>
        weightedPopulationXX eta (coMovingPath c u) U t x +
          (c - 2 * eta) *
            weightedPopulationX eta (coMovingPath c u) U t x +
          (eta ^ 2 - c * eta) *
            weightedPopulation eta (coMovingPath c u) U t x)) :
    Integrable (fun x =>
      weightedPopulation eta (coMovingPath c u) U t x *
        weightedPopulationXX eta (coMovingPath c u) U t x) := by
  have hA2 : Integrable (fun x : ℝ => ((A : WholeLineRealL2) x) ^ 2)
      volume :=
    (memLp_two_iff_integrable_sq (Lp.memLp A).1).1 (Lp.memLp A)
  have hgenerator2 : Integrable (fun x =>
      (weightedPopulationXX eta (coMovingPath c u) U t x +
        (c - 2 * eta) *
          weightedPopulationX eta (coMovingPath c u) U t x +
        (eta ^ 2 - c * eta) *
          weightedPopulation eta (coMovingPath c u) U t x) ^ 2) := by
    apply hA2.congr
    filter_upwards [hArep] with x hx
    rw [hx]
  exact (weightedPopulation_diffusion_data_of_spatialGenerator_sq
    hu2 hU2 hclose hWx2 hgenerator2).2.2.1
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The positive-lag generator stays continuous when its `L²` datum varies
continuously.  The proof separates the fixed-datum orbit from the datum
increment and controls the latter by the local positive-time operator norm. -/
theorem weightedMovingHeatL2Generator_variableDatum_continuousAt_of_pos
    {eta c tau r0 : ℝ} (hr0 : 0 < r0)
    {F : ℝ → WholeLineRealL2}
    (hF : ContinuousAt F (tau - r0)) :
    ContinuousAt
      (fun r => weightedMovingHeatL2Generator eta c r (F (tau - r)))
      r0 := by
  let l : ℝ := r0 / 2
  let R : ℝ := 2 * r0
  let C : ℝ :=
    weightedMovingHeatGeneratorHorizonConst eta c R * l⁻¹
  let D : ℝ → WholeLineRealL2 := fun r =>
    weightedMovingHeatL2Generator eta c r
      (F (tau - r) - F (tau - r0))
  have hl : 0 < l := by
    dsimp only [l]
    linarith
  have hR : 0 ≤ R := by
    dsimp only [R]
    linarith
  have harg : ContinuousAt (fun r : ℝ => tau - r) r0 :=
    continuousAt_const.sub continuousAt_id
  have hFarg : Tendsto (fun r : ℝ => F (tau - r)) (nhds r0)
      (nhds (F (tau - r0))) := hF.comp harg
  have hdiff : Tendsto
      (fun r : ℝ => F (tau - r) - F (tau - r0))
      (nhds r0) (nhds 0) := by
    have hconst : Tendsto (fun _ : ℝ => F (tau - r0)) (nhds r0)
        (nhds (F (tau - r0))) := tendsto_const_nhds
    simpa only [sub_self] using hFarg.sub hconst
  have hdiff_norm : Tendsto
      (fun r : ℝ => ‖F (tau - r) - F (tau - r0)‖)
      (nhds r0) (nhds 0) := by
    simpa only [norm_zero] using hdiff.norm
  have hmajor : Tendsto
      (fun r : ℝ => C * ‖F (tau - r) - F (tau - r0)‖)
      (nhds r0) (nhds 0) := by
    simpa only [mul_zero] using hdiff_norm.const_mul C
  have hnear : ∀ᶠ r : ℝ in nhds r0, r ∈ Set.Ioo l R := by
    apply Ioo_mem_nhds <;> dsimp only [l, R] <;> linarith
  have hD0 : Tendsto D (nhds r0) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun r => norm_nonneg (D r)) ?_ hmajor
    filter_upwards [hnear] with r hr
    have hrpos : 0 < r := hl.trans hr.1
    have hAnorm := weightedMovingHeatL2Generator_norm_le_horizon
      eta c R r ⟨hrpos, hr.2.le⟩
    have hinv : r ^ (-(1 : ℝ)) ≤ l⁻¹ := by
      rw [Real.rpow_neg_one]
      simpa only [one_div] using one_div_le_one_div_of_le hl hr.1.le
    have hAcoarse :
        ‖weightedMovingHeatL2Generator eta c r‖ ≤ C := by
      have hCnonneg :
          0 ≤ weightedMovingHeatGeneratorHorizonConst eta c R :=
        weightedMovingHeatGeneratorHorizonConst_nonneg
          (eta := eta) (c := c) hR
      have hmul := mul_le_mul_of_nonneg_left hinv
        hCnonneg
      exact hAnorm.trans (by simpa only [C] using hmul)
    calc
      ‖D r‖ ≤ ‖weightedMovingHeatL2Generator eta c r‖ *
          ‖F (tau - r) - F (tau - r0)‖ := by
        exact (weightedMovingHeatL2Generator eta c r).le_opNorm _
      _ ≤ C * ‖F (tau - r) - F (tau - r0)‖ := by
        exact mul_le_mul_of_nonneg_right hAcoarse (norm_nonneg _)
  have hfixed := weightedMovingHeatL2Generator_orbit_continuousAt_of_pos
    (eta := eta) (c := c) hr0 (F (tau - r0))
  have hsum := hD0.add hfixed
  have hsimpa := hsum; simp only [D, map_sub, sub_add_cancel, zero_add] at hsimpa ⊢; exact hsimpa
/-- A continuous forcing trajectory gives a continuous generator history on
the entire positive-lag half-line. -/
theorem weightedMovingHeatL2Generator_history_continuousOn_Ioi
    {eta c tau : ℝ} {F : ℝ → WholeLineRealL2}
    (hF : Continuous F) :
    ContinuousOn
      (fun r => weightedMovingHeatL2Generator eta c r (F (tau - r)))
      (Set.Ioi 0) := by
  intro r hr
  exact
    (weightedMovingHeatL2Generator_variableDatum_continuousAt_of_pos
      (eta := eta) (c := c) (tau := tau) hr hF.continuousAt).continuousWithinAt
/-- Restricting a positive-lag generator history to a measurable set preserves
strong measurability. -/
theorem weightedMovingHeatL2Generator_history_aestronglyMeasurable_restrict
    {eta c tau : ℝ} {F : ℝ → WholeLineRealL2}
    (hF : Continuous F) {s : Set ℝ}
    (hs : MeasurableSet s) (hsub : s ⊆ Set.Ioi 0) :
    AEStronglyMeasurable
      (fun r => weightedMovingHeatL2Generator eta c r (F (tau - r)))
      (volume.restrict s) := by
  exact
    ((weightedMovingHeatL2Generator_history_continuousOn_Ioi
      (eta := eta) (c := c) (tau := tau) hF).mono hsub).aestronglyMeasurable hs
/-- The base generator history is strongly measurable on every interval
`(0,H]`; no condition on the sign of `H` is needed. -/
theorem weightedMovingHeatL2Generator_history_aestronglyMeasurable_Ioc
    {eta c tau H : ℝ} {F : ℝ → WholeLineRealL2}
    (hF : Continuous F) :
    AEStronglyMeasurable
      (fun r => weightedMovingHeatL2Generator eta c r (F (tau - r)))
      (volume.restrict (Set.Ioc 0 H)) := by
  apply weightedMovingHeatL2Generator_history_aestronglyMeasurable_restrict
    (eta := eta) (c := c) (tau := tau) hF measurableSet_Ioc
  intro r hr
  exact hr.1
/-- A generator history is strongly measurable on every closed interval whose
left endpoint is strictly positive. -/
theorem weightedMovingHeatL2Generator_history_aestronglyMeasurable_Icc_of_pos
    {eta c tau e H : ℝ} {F : ℝ → WholeLineRealL2}
    (hF : Continuous F) (he : 0 < e) :
    AEStronglyMeasurable
      (fun r => weightedMovingHeatL2Generator eta c r (F (tau - r)))
      (volume.restrict (Set.Icc e H)) := by
  apply weightedMovingHeatL2Generator_history_aestronglyMeasurable_restrict
    (eta := eta) (c := c) (tau := tau) hF measurableSet_Icc
  intro r hr
  exact he.trans_le hr.1
/-- Natural version of the exact-weight mild right-derivative theorem.
Continuity of the forcing trajectory automatically supplies both generator
history measurability inputs and its endpoint continuity. -/
theorem weightedMovingHeatFullGeneratorCandidate_hasDerivWithinAt_right_of_continuous_forcing
    {eta c a t theta H K : ℝ}
    (hat : a < t) (htheta : 0 < theta)
    (hH : 0 ≤ H) (hK : 0 ≤ K)
    {F : ℝ → WholeLineRealL2} {Z₀ : WholeLineRealL2}
    (hFbound : ∀ s ∈ Set.Icc a t, ‖F s‖ ≤ K)
    (hFholder : ∀ s ∈ Set.Icc a t, ∀ q ∈ Set.Icc a t,
      ‖F s - F q‖ ≤ H * |s - q| ^ theta)
    (hhist_t : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t - q) (F q))
      volume a t)
    (hF : Continuous F)
    (hhist_full : ∀ h, 0 < h → IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t + h - q) (F q))
      volume a (t + h)) :
    HasDerivWithinAt
      (weightedMovingHeatFullGeneratorCandidate eta c a Z₀ F)
      (weightedMovingHeatFullGeneratorValue eta c a t Z₀ F + F t)
      (Set.Ici t) t := by
  apply weightedMovingHeatFullGeneratorCandidate_hasDerivWithinAt_right
    (F := F) (Z₀ := Z₀) hat htheta hH hK hFbound hFholder hhist_t
  · exact weightedMovingHeatL2Generator_history_aestronglyMeasurable_Ioc
      (eta := eta) (c := c) (tau := t) hF
  · intro e he _
    exact weightedMovingHeatL2Generator_history_aestronglyMeasurable_Icc_of_pos
      (eta := eta) (c := c) (tau := t + e) hF he
  · exact hF.continuousAt
  · exact hhist_full
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- A window-local representative of the conjugated spatial generator,
together with the actual right derivative and pointwise material derivative,
supplies the ordinary derivative of the weighted half energy. -/
theorem weightedHalfEnergy_hasDerivAt_of_generatorRepresentationWindow
    {eta c L R t : ℝ}
    {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {X A F : ℝ → WholeLineRealL2}
    (hLt : L < t) (htR : t < R)
    (hU2 : ContDiff ℝ 2 U)
    (hZcont : ContinuousOn (fun q => wholeLineRealL2Total
      (weightedPopulation eta (coMovingPath c u) U q))
      (Set.Ioo L R))
    (hXcont : ContinuousOn X (Set.Ioo L R))
    (hFcont : ContinuousOn F (Set.Ioo L R))
    (hu2 : ∀ q ∈ Set.Ioo L R,
      ContDiff ℝ 2 (coMovingPath c u q))
    (hclose : ∀ q ∈ Set.Ioo L R, Integrable (fun x =>
      Real.exp (2 * eta * x) *
        |coMovingPath c u q x - U x| ^ 2))
    (hWx2 : ∀ q ∈ Set.Ioo L R, Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U q x ^ 2))
    (hXrep : ∀ q ∈ Set.Ioo L R,
      (((X q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedPopulationX eta (coMovingPath c u) U q))
    (hArep : ∀ q ∈ Set.Ioo L R,
      (((A q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        fun x =>
          weightedPopulationXX eta (coMovingPath c u) U q x +
            (c - 2 * eta) *
              weightedPopulationX eta (coMovingPath c u) U q x +
            (eta ^ 2 - c * eta) *
              weightedPopulation eta (coMovingPath c u) U q x))
    (hZright : ∀ q ∈ Set.Ioo L R,
      HasDerivWithinAt (fun s => wholeLineRealL2Total
        (weightedPopulation eta (coMovingPath c u) U s))
        (A q + F q) (Set.Ici q) q)
    (hpoint : ∀ q ∈ Set.Ioo L R, ∀ x,
      HasDerivAt (fun s =>
        weightedPopulation eta (coMovingPath c u) U s x)
        (weightedPopulationT eta
          (coMovingMaterialTime c u) q x) q) :
    HasDerivAt (weightedHalfEnergy eta c u U)
      (∫ x : ℝ,
        weightedPopulation eta (coMovingPath c u) U t x *
          weightedPopulationT eta
            (coMovingMaterialTime c u) t x) t := by
  have hphi_meas : ∀ q ∈ Set.Ioo L R, AEStronglyMeasurable
      (weightedPopulation eta (coMovingPath c u) U q) volume := by
    intro q hq
    exact ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul
        ((hu2 q hq).continuous.sub hU2.continuous)).aestronglyMeasurable
  have hphi_sq : ∀ q ∈ Set.Ioo L R, Integrable (fun x : ℝ =>
      weightedPopulation eta (coMovingPath c u) U q x ^ 2) volume := by
    intro q hq
    exact weightedPopulation_sq_integrable_of_weighted_difference
      (hclose q hq)
  have hVrep : ∀ q ∈ Set.Ioo L R,
      ((((A q + F q : WholeLineRealL2) : ℝ → ℝ)) =ᵐ[volume]
        weightedPopulationT eta
          (coMovingMaterialTime c u) q) := by
    intro q hq
    let r : ℝ := (q + R) / 2
    have hqR : q < R := hq.2
    have hqr : q < r := by dsimp only [r]; linarith
    have hrR : r < R := by dsimp only [r]; linarith
    apply wholeLineRealL2Total_hasDerivWithinAt_coe_ae_of_pointwise_window
      hqr
    · intro s hs
      exact hphi_meas s ⟨hq.1.trans_le hs.1, hs.2.trans_lt hrR⟩
    · intro s hs
      exact hphi_sq s ⟨hq.1.trans_le hs.1, hs.2.trans_lt hrR⟩
    · exact hZright q hq
    · exact hpoint q hq
  have hpair : ∀ q ∈ Set.Ioo L R, ContinuousAt
      (fun s => ⟪wholeLineRealL2Total
        (weightedPopulation eta (coMovingPath c u) U s),
          A s + F s⟫) q := by
    intro q hq
    apply wholeLineRealL2_inner_generator_add_forcing_continuousAt
      (hZcont.continuousAt (isOpen_Ioo.mem_nhds hq))
      (hXcont.continuousAt (isOpen_Ioo.mem_nhds hq))
      (hFcont.continuousAt (isOpen_Ioo.mem_nhds hq))
    · have hopen : ∀ᶠ s in nhds q, s ∈ Set.Ioo L R :=
        isOpen_Ioo.mem_nhds hq
      filter_upwards [hopen] with s hs
      apply weightedPopulation_inner_spatialGenerator_eq
        (hu2 s hs) hU2 (hclose s hs) (hWx2 s hs)
      · exact wholeLineRealL2Total_coe_ae _
          (hphi_meas s hs) (hphi_sq s hs)
      · exact hXrep s hs
      · exact hArep s hs
  let a : ℝ := (L + t) / 2
  let b : ℝ := (t + R) / 2
  have hat : a < t := by dsimp only [a]; linarith
  have htb : t < b := by dsimp only [b]; linarith
  have hsub : Set.Icc a b ⊆ Set.Ioo L R := by
    rintro q ⟨hq1, hq2⟩
    dsimp only [a, b] at hq1 hq2
    constructor <;> linarith
  exact
    wholeLineHalfEnergy_hasDerivAt_of_continuous_right_pairing_canonicalL2
      (phi := weightedPopulation eta (coMovingPath c u) U)
      (phi_t := weightedPopulationT eta
        (coMovingMaterialTime c u))
      (V := fun q => A q + F q) hat htb isOpen_Ioo hsub
      hphi_meas hphi_sq hZcont hpair
      (fun q hq => hZright q (hsub ⟨hq.1, hq.2.le⟩)) hVrep
/-- Classical co-moving specialization.  The local generator representative
is constructed from the right derivative, pointwise PDE identity, and forcing
representative; no global weighted-state measurability premise is required. -/
theorem weightedHalfEnergy_hasDerivAt_of_exactGeneratorWindow_local
    (p : CMParams) {T eta c L R t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    {X A F : ℝ → WholeLineRealL2}
    (hL0 : 0 < L) (hLt : L < t) (htR : t < R) (hRT : R < T)
    (hsol : IsClassicalSolution p T u v)
    (hTW : IsTravelingWave p c U V)
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (hZcont : ContinuousOn (fun q => wholeLineRealL2Total
      (weightedPopulation eta (coMovingPath c u) U q))
      (Set.Ioo L R))
    (hXcont : ContinuousOn X (Set.Ioo L R))
    (hFcont : ContinuousOn F (Set.Ioo L R))
    (hu : ∀ q ∈ Set.Ioo L R, ∀ x, 0 ≤ coMovingPath c u q x)
    (hu2 : ∀ q ∈ Set.Ioo L R,
      ContDiff ℝ 2 (coMovingPath c u q))
    (hv2 : ∀ q ∈ Set.Ioo L R,
      ContDiff ℝ 2 (coMovingPath c v q))
    (hclose : ∀ q ∈ Set.Ioo L R, Integrable (fun x =>
      Real.exp (2 * eta * x) *
        |coMovingPath c u q x - U x| ^ 2))
    (hWx2 : ∀ q ∈ Set.Ioo L R, Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U q x ^ 2))
    (hXrep : ∀ q ∈ Set.Ioo L R,
      (((X q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedPopulationX eta (coMovingPath c u) U q))
    (hFrep : ∀ q ∈ Set.Ioo L R,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V q))
    (hZright : ∀ q ∈ Set.Ioo L R,
      HasDerivWithinAt (fun s => wholeLineRealL2Total
        (weightedPopulation eta (coMovingPath c u) U s))
        (A q + F q) (Set.Ici q) q)
    (hpoint : ∀ q ∈ Set.Ioo L R, ∀ x,
      HasDerivAt
        (fun s => weightedPopulation eta (coMovingPath c u) U s x)
        (weightedPopulationT eta
          (coMovingMaterialTime c u) q x) q) :
    HasDerivAt (weightedHalfEnergy eta c u U)
      (∫ x : ℝ,
        weightedPopulation eta (coMovingPath c u) U t x *
          weightedPopulationT eta
            (coMovingMaterialTime c u) t x) t := by
  have hphi_meas : ∀ q ∈ Set.Ioo L R, AEStronglyMeasurable
      (weightedPopulation eta (coMovingPath c u) U q) volume := by
    intro q hq
    exact ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul
        ((hu2 q hq).continuous.sub hU2.continuous)).aestronglyMeasurable
  have hphi_sq : ∀ q ∈ Set.Ioo L R, Integrable (fun x : ℝ =>
      weightedPopulation eta (coMovingPath c u) U q x ^ 2) volume := by
    intro q hq
    exact weightedPopulation_sq_integrable_of_weighted_difference
      (hclose q hq)
  have hArep : ∀ q ∈ Set.Ioo L R,
      (((A q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        fun x =>
          weightedPopulationXX eta (coMovingPath c u) U q x +
            (c - 2 * eta) *
              weightedPopulationX eta (coMovingPath c u) U q x +
            (eta ^ 2 - c * eta) *
              weightedPopulation eta (coMovingPath c u) U q x) := by
    intro q hq
    let r : ℝ := (q + R) / 2
    have hqR : q < R := hq.2
    have hqr : q < r := by dsimp only [r]; linarith
    have hrR : r < R := by dsimp only [r]; linarith
    have hq0 : 0 < q := hL0.trans hq.1
    have hqT : q < T := hq.2.trans hRT
    apply
      weightedFullGenerator_coe_ae_spatialGenerator_of_rightDerivative_window
        p hsol hq0 hqT hqr hTW (hu q hq)
          ((hu2 q hq).of_le (by norm_num)) (hv2 q hq)
          (hU2.of_le (by norm_num)) hV2
    · intro s hs
      exact hphi_meas s ⟨hq.1.trans_le hs.1, hs.2.trans_lt hrR⟩
    · intro s hs
      exact hphi_sq s ⟨hq.1.trans_le hs.1, hs.2.trans_lt hrR⟩
    · exact hZright q hq
    · exact hpoint q hq
    · exact hFrep q hq
  simpa only [weightedHalfEnergy] using
    (weightedHalfEnergy_hasDerivAt_of_generatorRepresentationWindow
      hLt htR hU2 hZcont hXcont hFcont hu2 hclose hWx2 hXrep hArep
      hZright hpoint)
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The actual weighted state has the full-generator right derivative on a
candidate window whenever the forcing is continuous and Hölder there. -/
theorem weightedPopulation_hasDerivWithinAt_right_of_candidate_window_continuous_forcing
    {eta c a r t theta H K : ℝ}
    {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {F : ℝ → WholeLineRealL2}
    (hat : a < t) (htr : t < r)
    (htheta : 0 < theta) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hactual : ∀ s ∈ Set.Icc a r,
      wholeLineRealL2Total (weightedPopulation eta u U s) =
        weightedMovingHeatFullGeneratorCandidate eta c a
          (wholeLineRealL2Total
            (weightedPopulation eta u U a)) F s)
    (hFbound : ∀ s ∈ Set.Icc a t, ‖F s‖ ≤ K)
    (hFholder : ∀ s ∈ Set.Icc a t, ∀ q ∈ Set.Icc a t,
      ‖F s - F q‖ ≤ H * |s - q| ^ theta)
    (hhist_t : IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t - q) (F q))
      volume a t)
    (hFcont : Continuous F)
    (hhist_full : ∀ h, 0 < h → IntervalIntegrable
      (fun q => weightedMovingHeatL2Semigroup eta c (t + h - q) (F q))
      volume a (t + h)) :
    HasDerivWithinAt
      (fun s => wholeLineRealL2Total
        (weightedPopulation eta u U s))
      (weightedMovingHeatFullGeneratorValue eta c a t
          (wholeLineRealL2Total
            (weightedPopulation eta u U a)) F + F t)
      (Set.Ici t) t := by
  let C : ℝ → WholeLineRealL2 :=
    weightedMovingHeatFullGeneratorCandidate eta c a
      (wholeLineRealL2Total (weightedPopulation eta u U a)) F
  have hC : HasDerivWithinAt C
      (weightedMovingHeatFullGeneratorValue eta c a t
          (wholeLineRealL2Total
            (weightedPopulation eta u U a)) F + F t)
      (Set.Ici t) t := by
    exact
      weightedMovingHeatFullGeneratorCandidate_hasDerivWithinAt_right_of_continuous_forcing
        hat htheta hH hK hFbound hFholder hhist_t hFcont hhist_full
  have heq : (fun s => wholeLineRealL2Total
      (weightedPopulation eta u U s)) =ᶠ[𝓝[Set.Ici t] t] C := by
    have hright : ∀ᶠ s in 𝓝[Set.Ici t] t, t ≤ s :=
      self_mem_nhdsWithin
    have hupper_nhds : ∀ᶠ s in 𝓝 t, s < r := Iio_mem_nhds htr
    have hupper : ∀ᶠ s in 𝓝[Set.Ici t] t, s < r :=
      hupper_nhds.filter_mono inf_le_left
    filter_upwards [hright, hupper] with s hts hsr
    exact hactual s ⟨hat.le.trans hts, hsr.le⟩
  have heqAt : wholeLineRealL2Total
      (weightedPopulation eta u U t) = C t :=
    hactual t ⟨hat.le, htr.le⟩
  exact hC.congr_of_eventuallyEq heq heqAt
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Window-local exact-generator data produce the half-energy derivative,
the diffusion pairing, and the weighted gradient square integrability at the
target time. -/
theorem weightedEnergy_coreIntegrability_of_exactGeneratorWindow_local
    (p : CMParams) {T eta c L R t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    {X A F : ℝ → WholeLineRealL2}
    (hL0 : 0 < L) (hLt : L < t) (htR : t < R) (hRT : R < T)
    (hsol : IsClassicalSolution p T u v)
    (hTW : IsTravelingWave p c U V)
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (hZcont : ContinuousOn (fun q => wholeLineRealL2Total
      (weightedPopulation eta (coMovingPath c u) U q))
      (Set.Ioo L R))
    (hXcont : ContinuousOn X (Set.Ioo L R))
    (hFcont : ContinuousOn F (Set.Ioo L R))
    (hu : ∀ q ∈ Set.Ioo L R, ∀ x, 0 ≤ coMovingPath c u q x)
    (hu2 : ∀ q ∈ Set.Ioo L R,
      ContDiff ℝ 2 (coMovingPath c u q))
    (hv2 : ∀ q ∈ Set.Ioo L R,
      ContDiff ℝ 2 (coMovingPath c v q))
    (hclose : ∀ q ∈ Set.Ioo L R, Integrable (fun x =>
      Real.exp (2 * eta * x) *
        |coMovingPath c u q x - U x| ^ 2))
    (hWx2 : ∀ q ∈ Set.Ioo L R, Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U q x ^ 2))
    (hXrep : ∀ q ∈ Set.Ioo L R,
      (((X q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedPopulationX eta (coMovingPath c u) U q))
    (hFrep : ∀ q ∈ Set.Ioo L R,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V q))
    (hZright : ∀ q ∈ Set.Ioo L R,
      HasDerivWithinAt (fun s => wholeLineRealL2Total
        (weightedPopulation eta (coMovingPath c u) U s))
        (A q + F q) (Set.Ici q) q)
    (hpoint : ∀ q ∈ Set.Ioo L R, ∀ x,
      HasDerivAt
        (fun s => weightedPopulation eta (coMovingPath c u) U s x)
        (weightedPopulationT eta
          (coMovingMaterialTime c u) q x) q) :
    HasDerivAt (weightedHalfEnergy eta c u U)
        (∫ x : ℝ,
          weightedPopulation eta (coMovingPath c u) U t x *
            weightedPopulationT eta
              (coMovingMaterialTime c u) t x) t ∧
      Integrable (fun x =>
        weightedPopulation eta (coMovingPath c u) U t x *
          weightedPopulationXX eta (coMovingPath c u) U t x) ∧
      Integrable (fun x =>
        weightedPopulationX eta (coMovingPath c u) U t x ^ 2) := by
  have htmem : t ∈ Set.Ioo L R := ⟨hLt, htR⟩
  have hhalf :=
    weightedHalfEnergy_hasDerivAt_of_exactGeneratorWindow_local
      p hL0 hLt htR hRT hsol hTW hU2 hV2 hZcont hXcont hFcont hu hu2
        hv2 hclose hWx2 hXrep hFrep hZright hpoint
  have hphi_meas : ∀ q ∈ Set.Ioo L R, AEStronglyMeasurable
      (weightedPopulation eta (coMovingPath c u) U q) volume := by
    intro q hq
    exact ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul
        ((hu2 q hq).continuous.sub hU2.continuous)).aestronglyMeasurable
  have hphi_sq : ∀ q ∈ Set.Ioo L R, Integrable (fun x : ℝ =>
      weightedPopulation eta (coMovingPath c u) U q x ^ 2) volume := by
    intro q hq
    exact weightedPopulation_sq_integrable_of_weighted_difference
      (hclose q hq)
  let r : ℝ := (t + R) / 2
  have htr : t < r := by dsimp only [r]; linarith
  have hrR : r < R := by dsimp only [r]; linarith
  have hArep : (((A t : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
      fun x =>
        weightedPopulationXX eta (coMovingPath c u) U t x +
          (c - 2 * eta) *
            weightedPopulationX eta (coMovingPath c u) U t x +
          (eta ^ 2 - c * eta) *
            weightedPopulation eta (coMovingPath c u) U t x) := by
    apply
      weightedFullGenerator_coe_ae_spatialGenerator_of_rightDerivative_window
        p hsol (hL0.trans hLt) (htR.trans hRT) htr hTW (hu t htmem)
          ((hu2 t htmem).of_le (by norm_num)) (hv2 t htmem)
          (hU2.of_le (by norm_num)) hV2
    · intro s hs
      exact hphi_meas s ⟨hLt.trans_le hs.1, hs.2.trans_lt hrR⟩
    · intro s hs
      exact hphi_sq s ⟨hLt.trans_le hs.1, hs.2.trans_lt hrR⟩
    · exact hZright t htmem
    · exact hpoint t htmem
    · exact hFrep t htmem
  have hdiff :=
    weightedPopulation_mul_second_integrable_of_generator_representation
      (hu2 t htmem) hU2 (hclose t htmem) (hWx2 t htmem) hArep
  exact ⟨hhalf, hdiff, hWx2 t htmem⟩
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Around every interior positive time there is a four-endpoint window on
which the damping-removal Volterra mass is strictly smaller than one. -/
theorem exists_weightedGeneratorShortWindow
    {eta c t T : ℝ} (ht0 : 0 < t) (htT : t < T) :
    ∃ L a r R : ℝ,
      0 < L ∧ L < a ∧ a < t ∧ t < r ∧ r < R ∧ R < T ∧
        R - L ≤ 1 ∧
        Real.exp (|eta ^ 2 - c * eta| * (r - a)) * (r - a) < 1 := by
  let K : ℝ := |eta ^ 2 - c * eta|
  let mass : ℝ → ℝ := fun q => Real.exp (K * q) * q
  have hmass_cont : ContinuousAt mass 0 := by
    dsimp only [mass]
    fun_prop
  rw [Metric.continuousAt_iff] at hmass_cont
  obtain ⟨e, he, hclose⟩ := hmass_cont 1 (by norm_num)
  let d : ℝ := min (e / 8)
    (min (t / 8) (min ((T - t) / 8) (1 / 8)))
  have hTt : 0 < T - t := sub_pos.mpr htT
  have hd : 0 < d := by
    dsimp only [d]
    exact lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have hde : d ≤ e / 8 := by
    dsimp only [d]
    exact min_le_left _ _
  have hdt : d ≤ t / 8 := by
    dsimp only [d]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hdT : d ≤ (T - t) / 8 := by
    dsimp only [d]
    exact (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))
  have hd1 : d ≤ 1 / 8 := by
    dsimp only [d]
    exact (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))
  have hfour_e : dist (4 * d) 0 < e := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (by norm_num) hd)]
    nlinarith
  have hmass_close := hclose hfour_e
  have hmass_zero : mass 0 = 0 := by simp [mass]
  have hmass_nonneg : 0 ≤ mass (4 * d) := by
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (by norm_num) hd.le)
  rw [hmass_zero, Real.dist_eq, sub_zero,
    abs_of_nonneg hmass_nonneg] at hmass_close
  refine ⟨t - 3 * d, t - 2 * d, t + 2 * d, t + 3 * d,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · have hgap : (t + 2 * d) - (t - 2 * d) = 4 * d := by ring
    rw [hgap]
    simpa only [K, mass] using hmass_close
end Chemotaxis.Paper1
end
end

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Candidate equality and one continuous Hölder forcing trajectory suffice
for the full right derivative of the actual exact-weight state. -/
theorem weightedPopulation_hasDerivWithinAt_right_of_candidate_window_continuous
    {eta c a r t theta H K : ℝ}
    {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {F : ℝ → WholeLineRealL2}
    (hat : a < t) (htr : t < r)
    (htheta : 0 < theta) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hactual : ∀ s ∈ Set.Icc a r,
      wholeLineRealL2Total (weightedPopulation eta u U s) =
        weightedMovingHeatFullGeneratorCandidate eta c a
          (wholeLineRealL2Total
            (weightedPopulation eta u U a)) F s)
    (hFbound : ∀ s ∈ Set.Icc a t, ‖F s‖ ≤ K)
    (hFholder : ∀ s ∈ Set.Icc a t, ∀ q ∈ Set.Icc a t,
      ‖F s - F q‖ ≤ H * |s - q| ^ theta)
    (hFcont : Continuous F) :
    HasDerivWithinAt
      (fun s => wholeLineRealL2Total
        (weightedPopulation eta u U s))
      (weightedMovingHeatFullGeneratorValue eta c a t
          (wholeLineRealL2Total
            (weightedPopulation eta u U a)) F + F t)
      (Set.Ici t) t := by
  apply
    weightedPopulation_hasDerivWithinAt_right_of_candidate_window_continuous_forcing
      hat htr htheta hH hK hactual hFbound hFholder
  · exact weightedMovingHeatL2Semigroup_intervalIntegrable_of_continuous
      hat.le hFcont
  · exact hFcont
  · intro h hh
    exact weightedMovingHeatL2Semigroup_intervalIntegrable_of_continuous
      (by linarith [hat]) hFcont
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The four regularity inputs of the weighted-energy calculation, produced
from realized state, gradient, and forcing trajectories on one window. -/
theorem weightedEnergy_regularHypotheses_of_realized_candidate_window
    (p : CMParams) {T eta c a r t theta H K : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    {X F : ℝ → WholeLineRealL2}
    (ha0 : 0 < a) (hat : a < t) (htr : t < r) (hrT : r < T)
    (htheta : 0 < theta) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hsol : IsClassicalSolution p T u v)
    (hTW : IsTravelingWave p c U V)
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (hXcont : ContinuousOn X (Set.Icc a r))
    (hFcont : Continuous F)
    (hFbound : ∀ q ∈ Set.Icc a r, ‖F q‖ ≤ K)
    (hFholder : ∀ s ∈ Set.Icc a r, ∀ q ∈ Set.Icc a r,
      ‖F s - F q‖ ≤ H * |s - q| ^ theta)
    (hactual : ∀ q ∈ Set.Icc a r,
      wholeLineRealL2Total
          (weightedPopulation eta (coMovingPath c u) U q) =
        weightedMovingHeatFullGeneratorCandidate eta c a
          (wholeLineRealL2Total
            (weightedPopulation eta (coMovingPath c u) U a)) F q)
    (hu : ∀ q ∈ Set.Ioo a r, ∀ x, 0 ≤ coMovingPath c u q x)
    (hu2 : ∀ q ∈ Set.Ioo a r,
      ContDiff ℝ 2 (coMovingPath c u q))
    (hv2 : ∀ q ∈ Set.Ioo a r,
      ContDiff ℝ 2 (coMovingPath c v q))
    (hclose : ∀ q ∈ Set.Ioo a r, Integrable (fun x =>
      Real.exp (2 * eta * x) *
        |coMovingPath c u q x - U x| ^ 2))
    (hWx2 : ∀ q ∈ Set.Ioo a r, Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U q x ^ 2))
    (hXrep : ∀ q ∈ Set.Ioo a r,
      (((X q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedPopulationX eta (coMovingPath c u) U q))
    (hFrep : ∀ q ∈ Set.Ioo a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V q))
    (hpoint : ∀ q ∈ Set.Ioo a r, ∀ x,
      HasDerivAt
        (fun s => weightedPopulation eta (coMovingPath c u) U s x)
        (weightedPopulationT eta
          (coMovingMaterialTime c u) q x) q) :
    ContDiff ℝ 2 (coMovingPath c u t) ∧
      HasDerivAt (weightedHalfEnergy eta c u U)
        (∫ x : ℝ,
          weightedPopulation eta (coMovingPath c u) U t x *
            weightedPopulationT eta
              (coMovingMaterialTime c u) t x) t ∧
      Integrable (fun x =>
        weightedPopulation eta (coMovingPath c u) U t x *
          weightedPopulationXX eta (coMovingPath c u) U t x) ∧
      Integrable (fun x =>
        weightedPopulationX eta (coMovingPath c u) U t x ^ 2) := by
  let A : ℝ → WholeLineRealL2 := fun q =>
    weightedMovingHeatFullGeneratorValue eta c a q
      (wholeLineRealL2Total
        (weightedPopulation eta (coMovingPath c u) U a)) F
  have hZcont : ContinuousOn (fun q => wholeLineRealL2Total
      (weightedPopulation eta (coMovingPath c u) U q))
      (Set.Ioo a r) :=
    (weightedPopulation_continuousOn_of_candidate_window_continuous_forcing
      (eta := eta) (c := c) (u := coMovingPath c u) (U := U)
      (a := a) (r := r) (hat.le.trans htr.le) hFcont hactual).mono
        Set.Ioo_subset_Icc_self
  have hZright : ∀ q ∈ Set.Ioo a r,
      HasDerivWithinAt (fun s => wholeLineRealL2Total
        (weightedPopulation eta (coMovingPath c u) U s))
        (A q + F q) (Set.Ici q) q := by
    intro q hq
    exact weightedPopulation_hasDerivWithinAt_right_of_candidate_window_continuous
      (eta := eta) (c := c) (u := coMovingPath c u) (U := U)
      hq.1 hq.2 htheta hH hK hactual
      (fun s hs => hFbound s ⟨hs.1, hs.2.trans hq.2.le⟩)
      (fun s hs z hz => hFholder s
        ⟨hs.1, hs.2.trans hq.2.le⟩ z
        ⟨hz.1, hz.2.trans hq.2.le⟩)
      hFcont
  have hcore :=
    weightedEnergy_coreIntegrability_of_exactGeneratorWindow_local
      p ha0 hat htr hrT hsol hTW hU2 hV2 hZcont
        (hXcont.mono Set.Ioo_subset_Icc_self) hFcont.continuousOn hu hu2
        hv2 hclose hWx2 hXrep hFrep hZright hpoint
  exact ⟨hu2 t ⟨hat, htr⟩, hcore⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- Exponential conjugation of the undamped moving heat flow.  Unlike the
modified-semigroup identity, no residual `exp (-t)` factor remains. -/
theorem exp_mul_wholeLineDriftHeatOp_eq_weightedMovingHeatEta
    {eta c t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ) :
    Real.exp (eta * x) * wholeLineDriftHeatOp c t f x =
      weightedMovingHeatEta eta c t
        (fun y => Real.exp (eta * y) * f y) x := by
  have hbase := exp_mul_movingFrameHeatOp_eq_weightedMovingHeatEta
    ht f x (eta := eta) (c := c)
  unfold wholeLineDriftHeatOp wholeLineCauchyMovingHeatOp
  unfold movingFrameHeatOp at hbase
  rw [show Real.exp (eta * x) *
      (Real.exp t * wholeLineCauchyHeatOp t f (x + c * t)) =
      Real.exp t *
        (Real.exp (eta * x) *
          wholeLineCauchyHeatOp t f (x + c * t)) by ring,
    hbase]
  rw [← mul_assoc, ← Real.exp_add]
  simp
/-- Exponential conjugation of the canonical co-moving drift restart gives
the exact-weight full-generator restart.  The source is the physical
chemotaxis/reaction forcing itself; no damping term and no differentiated
weighted flux are introduced. -/
theorem wholeLineCauchyBUCMildFixedPoint_weighted_generator_restart
    (p : CMParams) {M T a b theta zeta eta c D E : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a < b) (hbT : b < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
    (hrel : zeta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ y,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 y ∈
        Set.Icc (0 : ℝ) M)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw))) (x : ℝ) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let u : ℝ → ℝ → ℝ := fun s y =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 y
    let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
    weightedPopulation eta (coMovingPath c u) Uw b x =
      weightedMovingHeatEta eta c (b - a)
          (weightedPopulation eta (coMovingPath c u) Uw a) x +
        ∫ s in a..b, weightedMovingHeatEta eta c (b - s)
          (weightedGeneratorForcing p eta
            (coMovingPath c u) (coMovingPath c v) Uw Vw s) x := by
  dsimp only
  let Traj : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let Ext : ℝ → WholeLineBUC := wholeLineBUCTrajectoryExtend hT Traj
  let u : ℝ → ℝ → ℝ := fun s y => (Ext s).1 y
  let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
  have hraw :=
    wholeLineCauchyBUCMildFixedPoint_coMoving_wavePerturbation_drift_restart
      p hM hT ha hab hbT u₀ hsmall htheta0 htheta1 hzeta0 hzeta1 hrel
        hstrip hTW hbound hreg hD hE hUd hUdd hUddcont x
  have hhom := exp_mul_wholeLineDriftHeatOp_eq_weightedMovingHeatEta
    (eta := eta) (c := c) (t := b - a) (sub_pos.mpr hab)
      (fun y => (Ext a).1 (y + c * a) - Uw y) x
  change Real.exp (eta * x) * ((Ext b).1 (x + c * b) - Uw x) = _
  rw [show (Ext b).1 (x + c * b) - Uw x =
      wholeLineDriftHeatOp c (b - a)
          (fun y => (Ext a).1 (y + c * a) - Uw y) x +
        ∫ s in a..b, wholeLineDriftHeatOp c (b - s)
          (canonicalGeneratorForcingRaw p c hM hT
            Traj Uw Vw s) x by
      simpa [Traj, Ext] using hraw,
    mul_add, hhom]
  change weightedMovingHeatEta eta c (b - a)
      (weightedPopulation eta (coMovingPath c u) Uw a) x +
      Real.exp (eta * x) *
        ∫ s in a..b, wholeLineDriftHeatOp c (b - s)
          (canonicalGeneratorForcingRaw p c hM hT
            Traj Uw Vw s) x = _
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Measure.ae_ne volume b] with s hsb hsI
  rw [Set.uIoc_of_le hab.le] at hsI
  have hsb' : s < b := lt_of_le_of_ne hsI.2 hsb
  have hs0 : 0 ≤ s := ha.le.trans hsI.1.le
  have hsT : s ≤ T := hsI.2.trans hbT.le
  let zs : Set.Icc (0 : ℝ) T := ⟨s, hs0, hsT⟩
  have hstripS : ∀ y, (Ext s).1 y ∈ Set.Icc (0 : ℝ) M := by
    intro y
    rw [show Ext s = Traj zs by
      exact wholeLineBUCTrajectoryExtend_eq hT Traj zs.2]
    exact hstrip zs y
  have hconj := exp_mul_wholeLineDriftHeatOp_eq_weightedMovingHeatEta
    (eta := eta) (c := c) (t := b - s) (sub_pos.mpr hsb')
      (canonicalGeneratorForcingRaw p c hM hT Traj Uw Vw s) x
  rw [hconj]
  congr 2
  funext y
  simpa [u, v, Ext, Traj] using
    (canonicalGeneratorForcingRaw_exp_eq_weighted
      (eta := eta) (c := c) (s := s)
      p hM hT Traj Uw Vw hstripS y)
/-- A pointwise full-generator restart lifts directly to `L²` under
joint measurability, a uniform forcing square budget, and measurable `L²`
realizations.  Neither the state nor the forcing trajectory is assumed
continuous in time. -/
theorem weightedMovingHeatFullGeneratorCandidate_eq_of_pointwise_restart_bounded_measurable
    {eta c a r Cf : ℝ} (har : a < r) (hCf : 0 ≤ Cf)
    {z f : ℝ → ℝ → ℝ} {F : ℝ → WholeLineRealL2}
    (hz_joint : Measurable (Function.uncurry z))
    (hf_joint : Measurable (Function.uncurry f))
    (hz_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => z q x ^ 2) volume)
    (hf_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, f q x ^ 2) ≤ Cf)
    (hFrep : ∀ q ∈ Set.Icc a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q))
    (hFtime : AEStronglyMeasurable F volume)
    (hpoint : ∀ᵐ x ∂volume,
      z r x = weightedMovingHeatEta eta c (r - a) (z a) x +
        ∫ q in a..r,
          weightedMovingHeatEta eta c (r - q) (f q) x) :
    wholeLineRealL2Total (z r) =
      weightedMovingHeatFullGeneratorCandidate eta c a
        (wholeLineRealL2Total (z a)) F r := by
  have hz_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (z q) volume := by
    intro q hq
    exact hz_joint.of_uncurry_left.aestronglyMeasurable
  have hf_meas : ∀ q ∈ Set.Icc a r,
      AEStronglyMeasurable (f q) volume := by
    intro q hq
    exact hf_joint.of_uncurry_left.aestronglyMeasurable
  have hFeq : ∀ q ∈ Set.Icc a r,
      wholeLineRealL2Total (f q) = F q := by
    intro q hq
    apply Lp.ext
    filter_upwards [wholeLineRealL2Total_coe_ae (f q)
        (hf_meas q hq) (hf_sq q hq), hFrep q hq]
      with x htotal hrep
    rw [htotal, hrep]
  have hhistF : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q) (F q))
      (volume.restrict (Set.Icc a r)) :=
    weightedMovingHeatL2Semigroup_terminal_history_aestronglyMeasurable_of_aestronglyMeasurable
      (eta := eta) (c := c) (tau := r) (a := a) (r := r) hFtime
  have hhistTotal : AEStronglyMeasurable
      (fun q => weightedMovingHeatL2Semigroup eta c (r - q)
        (wholeLineRealL2Total (f q)))
      (volume.restrict (Set.Icc a r)) := by
    apply hhistF.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    rw [hFeq q hq]
  have hjointHeat : AEStronglyMeasurable
      (fun w : ℝ × ℝ =>
        weightedMovingHeatEta eta c (r - w.1) (f w.1) w.2)
      ((volume.restrict (Set.Ioc a r)).prod volume) :=
    (weightedMovingHeatEta_history_stronglyMeasurable_of_joint_measurable_bounded
      (eta := eta) (c := c) (tau := r) hf_joint).aestronglyMeasurable
  have hraw :=
    weightedMovingHeatL2Semigroup_mild_restart_eq_of_pointwise_total_of_uniform_square_bound
      (eta := eta) (c := c) har hCf hz_meas hz_sq hf_meas hf_sq
        hf_le hhistTotal hjointHeat hpoint
  rw [hraw]
  unfold weightedMovingHeatFullGeneratorCandidate
  congr 1
  apply intervalIntegral.integral_congr
  intro q hq
  rw [Set.uIcc_of_le har.le] at hq
  change weightedMovingHeatL2Semigroup eta c (r - q)
      (wholeLineRealL2Total (f q)) =
    weightedMovingHeatL2Semigroup eta c (r - q) (F q)
  rw [hFeq q hq]
/-- Closed-window form of the continuity-free pointwise-to-`L²` lift.  The
left endpoint is the semigroup identity; every later terminal slice uses the
same joint measurability, square budget, and measurable Hilbert forcing. -/
theorem
    weightedMovingHeatFullGeneratorCandidate_eq_on_window_of_pointwise_restart_bounded_measurable
    {eta c a r Cf : ℝ} (hCf : 0 ≤ Cf)
    {z f : ℝ → ℝ → ℝ} {F : ℝ → WholeLineRealL2}
    (hz_joint : Measurable (Function.uncurry z))
    (hf_joint : Measurable (Function.uncurry f))
    (hz_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => z q x ^ 2) volume)
    (hf_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => f q x ^ 2) volume)
    (hf_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, f q x ^ 2) ≤ Cf)
    (hFrep : ∀ q ∈ Set.Icc a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q))
    (hFtime : AEStronglyMeasurable F volume)
    (hpoint : ∀ t ∈ Set.Ioc a r, ∀ᵐ x ∂volume,
      z t x = weightedMovingHeatEta eta c (t - a) (z a) x +
        ∫ q in a..t,
          weightedMovingHeatEta eta c (t - q) (f q) x) :
    ∀ t ∈ Set.Icc a r,
      wholeLineRealL2Total (z t) =
        weightedMovingHeatFullGeneratorCandidate eta c a
          (wholeLineRealL2Total (z a)) F t := by
  intro t ht
  rcases ht.1.eq_or_lt with hta | hat
  · subst t
    simp [weightedMovingHeatFullGeneratorCandidate,
      weightedMovingHeatL2Semigroup_zero]
  · exact
      weightedMovingHeatFullGeneratorCandidate_eq_of_pointwise_restart_bounded_measurable
        hat hCf hz_joint hf_joint
          (fun q hq => hz_sq q ⟨hq.1, hq.2.trans ht.2⟩)
          (fun q hq => hf_sq q ⟨hq.1, hq.2.trans ht.2⟩)
          (fun q hq => hf_le q ⟨hq.1, hq.2.trans ht.2⟩)
          (fun q hq => hFrep q ⟨hq.1, hq.2.trans ht.2⟩)
          hFtime (hpoint t ⟨hat, ht.2⟩)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The signal component of a regular traveling wave is `C²`; continuity
of its second derivative follows directly from the elliptic wave ODE. -/
theorem TravelingWaveRegularity.V_contDiff_two
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V)
    (hTW : IsTravelingWave p c U V) :
    ContDiff ℝ 2 V := by
  have hVdiff : Differentiable ℝ V := hreg.V_diff
  have hVderivDiff : Differentiable ℝ (deriv V) := hreg.V_deriv_diff
  have hsecondEq : deriv (deriv V) = fun x => V x - (U x) ^ p.γ := by
    funext x
    have hiD2 : iteratedDeriv 2 V x = deriv (deriv V) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
        iteratedDeriv_one]
    have hode := hTW.ode_V x
    rw [hiD2] at hode
    linarith
  have hsecondCont : Continuous (deriv (deriv V)) := by
    rw [hsecondEq]
    exact hVdiff.continuous.sub
      (hreg.U_cont.rpow_const
        (fun _ => Or.inr (by linarith [p.hγ] : 0 ≤ p.γ)))
  have hderivC1 : ContDiff ℝ 1 (deriv V) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hVderivDiff, hsecondCont⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hVdiff, by simp, hderivC1⟩
/-- The population component of a regular traveling wave is `C²`; the
wave equation realizes its second derivative as a continuous lower-order
expression. -/
theorem TravelingWaveRegularity.U_contDiff_two
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V)
    (hTW : IsTravelingWave p c U V) :
    ContDiff ℝ 2 U := by
  have hUdiff : Differentiable ℝ U := hreg.U_diff
  have hVdiff : Differentiable ℝ V := hreg.V_diff
  have hVderivDiff : Differentiable ℝ (deriv V) := hreg.V_deriv_diff
  have hVxcont : Continuous (deriv V) := hVderivDiff.continuous
  have hU0 : ∀ x, 0 ≤ U x := fun x => (hTW.U_pos x).le
  have hsecondEq : deriv (deriv U) = fun x =>
      -(c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) * deriv U x +
        (p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) -
          U x * (1 - (U x) ^ p.α)) := by
    funext x
    have hchem := wave_chemotaxis_deriv_expand p (hreg.U_diff x)
      (hreg.V_deriv_diff x) (hU0 x)
      (by have := hTW.ode_V x; linarith)
    have hiD2 : iteratedDeriv 2 U x = deriv (deriv U) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
        iteratedDeriv_one]
    have hode := hTW.ode_U x
    rw [hchem, hiD2] at hode
    linarith
  have hpowm1 : Continuous (fun x => (U x) ^ (p.m - 1)) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hm] : 0 ≤ p.m - 1))
  have hpowm : Continuous (fun x => (U x) ^ p.m) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hm] : 0 ≤ p.m))
  have hpowgamma : Continuous (fun x => (U x) ^ p.γ) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hγ] : 0 ≤ p.γ))
  have hpowalpha : Continuous (fun x => (U x) ^ p.α) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hα] : 0 ≤ p.α))
  have hsecondCont : Continuous (deriv (deriv U)) := by
    rw [hsecondEq]
    have hchemCoeff : Continuous (fun x =>
        p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) :=
      (((continuous_const.mul continuous_const).mul hpowm1).mul hVxcont)
    have hdrift : Continuous (fun x =>
        c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) :=
      continuous_const.sub hchemCoeff
    have hfirst : Continuous (fun x =>
        -(c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) *
          deriv U x) :=
      hdrift.neg.mul hreg.deriv_U_cont
    have hsignal : Continuous (fun x => V x - (U x) ^ p.γ) :=
      hVdiff.continuous.sub hpowgamma
    have hchem : Continuous (fun x =>
        p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ)) :=
      (continuous_const.mul hpowm).mul hsignal
    have honeMinus : Continuous (fun x => 1 - (U x) ^ p.α) :=
      continuous_const.sub hpowalpha
    have hreaction : Continuous (fun x => U x * (1 - (U x) ^ p.α)) :=
      hreg.U_cont.mul honeMinus
    exact hfirst.add (hchem.sub hreaction)
  have hderivC1 : ContDiff ℝ 1 (deriv U) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hreg.deriv_U_diff, hsecondCont⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hUdiff, by simp, hderivC1⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A scalar square-modulus estimate on the physical window is the
corresponding norm modulus for the canonical time-clamped `L²` trajectory.
-/
theorem wholeLineRealL2PositiveWindowTrajectory_norm_sub_le_of_integral_sub_sq_le_modulus
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ → ℝ}
    (hg_meas : ∀ q ∈ Set.Icc a b,
      AEStronglyMeasurable (g q) volume)
    (hg_sq : ∀ q ∈ Set.Icc a b,
      Integrable (fun x : ℝ => g q x ^ 2) volume)
    {s t C rho : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hC : 0 ≤ C) (hrho : 0 ≤ rho)
    (hbound : (∫ x : ℝ, (g s x - g t x) ^ 2) ≤ C * rho ^ 2) :
    ‖wholeLineRealL2PositiveWindowTrajectory hab g s -
        wholeLineRealL2PositiveWindowTrajectory hab g t‖ ≤
      Real.sqrt C * rho := by
  let tau : ℝ → ℝ := fun q => (Set.projIcc a b hab q : ℝ)
  let gc : ℝ → ℝ → ℝ := fun q => g (tau q)
  have htau_mem : ∀ q, tau q ∈ Set.Icc a b :=
    fun q => (Set.projIcc a b hab q).2
  have hgc_meas : ∀ q, AEStronglyMeasurable (gc q) volume :=
    fun q => hg_meas (tau q) (htau_mem q)
  have hgc_sq : ∀ q, Integrable (fun x : ℝ => gc q x ^ 2) volume :=
    fun q => hg_sq (tau q) (htau_mem q)
  have heq : wholeLineRealL2PositiveWindowTrajectory hab g =
      wholeLineRealL2Section gc hgc_meas hgc_sq := by
    funext q
    rw [wholeLineRealL2PositiveWindowTrajectory, wholeLineRealL2Total,
      dif_pos ⟨hgc_meas q, hgc_sq q⟩]
    rfl
  rw [heq]
  have htaus : tau s = s := by
    dsimp only [tau]
    exact congrArg Subtype.val (Set.projIcc_of_mem hab hs)
  have htaut : tau t = t := by
    dsimp only [tau]
    exact congrArg Subtype.val (Set.projIcc_of_mem hab ht)
  apply wholeLineRealL2Section_norm_sub_le_of_integral_sub_sq_le_modulus
    hgc_meas hgc_sq hC hrho
  simpa only [gc, htaus, htaut] using hbound
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A scalar family which is measurable in space and locally Holder in time,
uniformly in space, remains jointly measurable after clamping time to a
closed interval. -/
theorem measurable_uncurry_projIcc_of_local_rpow_holder
    {a b alpha H : ℝ} (hab : a ≤ b) (halpha : 0 < alpha) (hH : 0 ≤ H)
    {f : ℝ → ℝ → ℝ}
    (hf_meas : ∀ q ∈ Set.Icc a b, Measurable (f q))
    (hf_holder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ∀ x : ℝ, |s - t| ≤ 1 →
        |f s x - f t x| ≤ H * |s - t| ^ alpha) :
    Measurable (Function.uncurry (fun q =>
      f ((Set.projIcc a b hab q : Set.Icc a b).1))) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro x
    apply continuous_of_local_rpow_holder halpha
    · intro s t hst
      let ps : ℝ := (Set.projIcc a b hab s : Set.Icc a b).1
      let pt : ℝ := (Set.projIcc a b hab t : Set.Icc a b).1
      have hps : ps ∈ Set.Icc a b := (Set.projIcc a b hab s).2
      have hpt : pt ∈ Set.Icc a b := (Set.projIcc a b hab t).2
      have hproj : |ps - pt| ≤ |s - t| := by
        have hraw := (LipschitzWith.projIcc hab).dist_le_mul s t
        have hsimpa := hraw; simp only [NNReal.coe_one, one_mul, Real.dist_eq, ps, pt] at hsimpa ⊢;
        exact hsimpa
      have hpow : |ps - pt| ^ alpha ≤ |s - t| ^ alpha :=
        Real.rpow_le_rpow (abs_nonneg _) hproj halpha.le
      rw [Real.norm_eq_abs]
      calc
        |f ps x - f pt x| ≤ H * |ps - pt| ^ alpha :=
          hf_holder ps hps pt hpt x (hproj.trans hst)
        _ ≤ H * |s - t| ^ alpha := mul_le_mul_of_nonneg_left hpow hH
  · intro q
    exact hf_meas _ (Set.projIcc a b hab q).2
/-- The genuine weighted generator forcing is a continuous spatial function
on every classical `C²` slice.  The proof uses the physical product-rule
representative, so no continuity of a formal `deriv` is assumed. -/
theorem weightedGeneratorForcing_continuous_of_classical_slices
    (p : CMParams) {T eta c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V) :
    Continuous (weightedGeneratorForcing p eta
      (coMovingPath c u) (coMovingPath c v) U V t) := by
  let physical : ℝ → ℝ := fun x =>
    (-p.χ) * (Real.exp (eta * x) *
      ((p.m * (coMovingPath c u t x) ^ (p.m - 1) *
            deriv (coMovingPath c u t) x * deriv (coMovingPath c v t) x +
          (coMovingPath c u t x) ^ p.m *
            (coMovingPath c v t x - (coMovingPath c u t x) ^ p.γ)) -
        (p.m * (U x) ^ (p.m - 1) * deriv U x * deriv V x +
          (U x) ^ p.m * (V x - (U x) ^ p.γ)))) +
      Real.exp (eta * x) *
        (reactionFun p.α (coMovingPath c u t x) - reactionFun p.α (U x))
  have hphysical : Continuous physical := by
    have hexp : Continuous (fun x : ℝ => Real.exp (eta * x)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hu : Continuous (coMovingPath c u t) := hu2.continuous
    have hv : Continuous (coMovingPath c v t) := hv2.continuous
    have hUc : Continuous U := hU2.continuous
    have hVc : Continuous V := hV2.continuous
    have hux : Continuous (deriv (coMovingPath c u t)) :=
      hu2.continuous_deriv (by norm_num)
    have hvx : Continuous (deriv (coMovingPath c v t)) :=
      hv2.continuous_deriv (by norm_num)
    have hUx : Continuous (deriv U) := hU2.continuous_deriv (by norm_num)
    have hVx : Continuous (deriv V) := hV2.continuous_deriv (by norm_num)
    have hm0 : 0 ≤ p.m := zero_le_one.trans p.hm
    have hm10 : 0 ≤ p.m - 1 := sub_nonneg.mpr p.hm
    have hgamma0 : 0 ≤ p.γ := zero_le_one.trans p.hγ
    have hupowm : Continuous (fun x => (coMovingPath c u t x) ^ p.m) :=
      (Real.continuous_rpow_const hm0).comp hu
    have hupowm1 : Continuous
        (fun x => (coMovingPath c u t x) ^ (p.m - 1)) :=
      (Real.continuous_rpow_const hm10).comp hu
    have hupowgamma : Continuous
        (fun x => (coMovingPath c u t x) ^ p.γ) :=
      (Real.continuous_rpow_const hgamma0).comp hu
    have hUpowm : Continuous (fun x => (U x) ^ p.m) :=
      (Real.continuous_rpow_const hm0).comp hUc
    have hUpowm1 : Continuous (fun x => (U x) ^ (p.m - 1)) :=
      (Real.continuous_rpow_const hm10).comp hUc
    have hUpowgamma : Continuous (fun x => (U x) ^ p.γ) :=
      (Real.continuous_rpow_const hgamma0).comp hUc
    have hdynamic : Continuous (fun x =>
        p.m * (coMovingPath c u t x) ^ (p.m - 1) *
            deriv (coMovingPath c u t) x * deriv (coMovingPath c v t) x +
          (coMovingPath c u t x) ^ p.m *
            (coMovingPath c v t x - (coMovingPath c u t x) ^ p.γ)) :=
      (((continuous_const.mul hupowm1).mul hux).mul hvx).add
        (hupowm.mul (hv.sub hupowgamma))
    have hwave : Continuous (fun x =>
        p.m * (U x) ^ (p.m - 1) * deriv U x * deriv V x +
          (U x) ^ p.m * (V x - (U x) ^ p.γ)) :=
      (((continuous_const.mul hUpowm1).mul hUx).mul hVx).add
        (hUpowm.mul (hVc.sub hUpowgamma))
    have hflux : Continuous (fun x =>
        (-p.χ) * (Real.exp (eta * x) *
          ((p.m * (coMovingPath c u t x) ^ (p.m - 1) *
                deriv (coMovingPath c u t) x *
                deriv (coMovingPath c v t) x +
              (coMovingPath c u t x) ^ p.m *
                (coMovingPath c v t x - (coMovingPath c u t x) ^ p.γ)) -
            (p.m * (U x) ^ (p.m - 1) * deriv U x * deriv V x +
              (U x) ^ p.m * (V x - (U x) ^ p.γ))))) :=
      continuous_const.mul (hexp.mul (hdynamic.sub hwave))
    have hreact : Continuous (fun x =>
        Real.exp (eta * x) *
          (reactionFun p.α (coMovingPath c u t x) - reactionFun p.α (U x))) :=
      hexp.mul
        (((continuous_reactionFun (zero_le_one.trans p.hα)).comp hu).sub
          ((continuous_reactionFun (zero_le_one.trans p.hα)).comp hUc))
    exact hflux.add hreact
  apply hphysical.congr
  intro x
  dsimp only [physical]
  unfold weightedGeneratorForcing
  rw [coMovingFluxDerivative_realization_of_classical
      p hsol ht0 htT (hu2.of_le (by norm_num)) hv2,
    waveFluxDerivative_realization p hTW
      (hU2.of_le (by norm_num)) hV2]
  ring
/-- The canonical mild fixed point supplies the population strip and the
`C²` population/signal slices uniformly on every closed positive window. -/
theorem wholeLineCauchyBUCMildFixedPoint_positive_window_slice_data
    (p : CMParams) {M T a b c : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let u : ℝ → ℝ → ℝ := fun s x =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 x
    let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
    IsClassicalSolution p T u v ∧
      (∀ s ∈ Set.Icc a b, ∀ x,
        coMovingPath c u s x ∈ Set.Icc (0 : ℝ) M) ∧
      (∀ s ∈ Set.Icc a b, ContDiff ℝ 2 (coMovingPath c u s)) ∧
      ∀ s ∈ Set.Icc a b, ContDiff ℝ 2 (coMovingPath c v s) := by
  dsimp only
  let Traj : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let u : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 x
  let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
  have hTpos : 0 < T := ha.trans_le (hab.trans hbT.le)
  have hsol : IsClassicalSolution p T u v := by
    simpa only [u, v, Traj] using
      (wholeLineCauchyBUCMildFixedPoint_isClassicalSolution
        p (theta := (1 / 2 : ℝ)) (eta := (1 / 4 : ℝ))
          hM hTpos u₀ hsmall
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hstrip)
  have huM : ∀ s ∈ Set.Icc a b, ∀ x,
      coMovingPath c u s x ∈ Set.Icc (0 : ℝ) M := by
    intro s hs x
    let zs : Set.Icc (0 : ℝ) T :=
      ⟨s, ha.le.trans hs.1, hs.2.trans hbT.le⟩
    have hext : wholeLineBUCTrajectoryExtend hT Traj s = Traj zs :=
      wholeLineBUCTrajectoryExtend_eq hT Traj zs.2
    simpa only [coMovingPath, u, hext] using hstrip zs (x + c * s)
  have hu2 : ∀ s ∈ Set.Icc a b,
      ContDiff ℝ 2 (coMovingPath c u s) := by
    intro s hs
    have hs0 : 0 < s := ha.trans_le hs.1
    have hsT : s ≤ T := hs.2.trans hbT.le
    let zs : Set.Icc (0 : ℝ) T := ⟨s, hs0.le, hsT⟩
    have hwindow : ∀ r ∈ Set.Icc (s / 2) s, ∀ x,
        (wholeLineBUCTrajectoryExtend hT Traj r).1 x ∈
          Set.Icc (0 : ℝ) M := by
      intro r hr x
      have hrT : r ∈ Set.Icc (0 : ℝ) T :=
        ⟨(half_pos hs0).le.trans hr.1, hr.2.trans hsT⟩
      rw [wholeLineBUCTrajectoryExtend_eq hT Traj hrT]
      exact hstrip ⟨r, hrT⟩ x
    have hslice : ContDiff ℝ 2 (fun x => (Traj zs).1 x) := by
      simpa only [Traj] using
        (wholeLineCauchyBUCMildFixedPoint_slice_contDiff_two_positive
          (theta := (1 / 2 : ℝ)) (eta := (1 / 4 : ℝ))
          p hM hT u₀ hsmall zs hs0
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hwindow)
    have hext : wholeLineBUCTrajectoryExtend hT Traj s = Traj zs :=
      wholeLineBUCTrajectoryExtend_eq hT Traj zs.2
    change ContDiff ℝ 2
      (fun x => (wholeLineBUCTrajectoryExtend hT Traj s).1 (x + c * s))
    rw [hext]
    exact ContDiff.two_shift hslice (c * s)
  have hv2 : ∀ s ∈ Set.Icc a b,
      ContDiff ℝ 2 (coMovingPath c v s) := by
    intro s hs
    have huCphys : IsCUnifBdd (u s) := by
      dsimp only [u]
      exact WholeLineBUC.isCUnifBdd
        (wholeLineBUCTrajectoryExtend hT Traj s)
    have hu0phys : ∀ x, 0 ≤ u s x := by
      intro x
      have hsT : s ∈ Set.Icc (0 : ℝ) T :=
        ⟨ha.le.trans hs.1, hs.2.trans hbT.le⟩
      have hext := wholeLineBUCTrajectoryExtend_eq hT Traj hsT
      simpa only [u, hext] using (hstrip ⟨s, hsT⟩ x).1
    have hvEq : coMovingPath c v s =
        frozenElliptic p (coMovingPath c u s) := by
      change (fun x => frozenElliptic p (u s) (x + c * s)) =
        frozenElliptic p (fun x => u s (x + c * s))
      exact (frozenElliptic_comp_add_const_fun p huCphys hu0phys (c * s)).symm
    rw [hvEq]
    have huC : IsCUnifBdd (coMovingPath c u s) := by
      exact isCUnifBdd_comp_add_const huCphys (c * s)
    exact frozenElliptic_contDiff_two_of_cunifBdd_nonneg
      p huC (fun x => (huM s hs x).1)
  exact ⟨hsol, huM, hu2, hv2⟩
/-- Natural raw/weighted forcing data on a closed positive canonical
window.  The theorem exports one time exponent, one raw ceiling, spatial
continuity of every slice, and joint measurability of both clamped scalar
representatives. -/
theorem exists_canonicalGeneratorForcingRaw_positive_window_natural_data
    (p : CMParams) {M T a b eta c FD : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (hMChi : MChi p ≤ M)
    (hFD : 0 ≤ FD)
    (hwaveFlux : ∀ x,
      |deriv (fun y => U y ^ p.m * deriv V y) x| ≤ FD) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let u : ℝ → ℝ → ℝ := fun s x =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 x
    let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
    ∃ alpha H D : ℝ,
      0 < alpha ∧ alpha ≤ 1 ∧ 0 ≤ H ∧ 0 ≤ D ∧
      (∀ s ∈ Set.Icc a b,
        Continuous (canonicalGeneratorForcingRaw
          p c hM hT Traj U V s)) ∧
      (∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
        |s - t| ≤ 1 →
        |canonicalGeneratorForcingRaw p c hM hT Traj U V s x -
            canonicalGeneratorForcingRaw p c hM hT Traj U V t x| ≤
          H * |s - t| ^ alpha) ∧
      (∀ s ∈ Set.Icc a b, ∀ x,
        |canonicalGeneratorForcingRaw
          p c hM hT Traj U V s x| ≤ D) ∧
      Measurable (Function.uncurry
        (canonicalGeneratorForcingRawPositiveWindowClamped
          p c hM hT Traj U V hab)) ∧
      Measurable (Function.uncurry
        (weightedGeneratorForcingPositiveWindowClamped
          p eta c hM hT Traj U V hab)) ∧
      ∀ s ∈ Set.Icc a b, ∀ x,
        weightedGeneratorForcingPositiveWindowClamped
            p eta c hM hT Traj U V hab s x =
          weightedGeneratorForcing p eta
            (coMovingPath c u) (coMovingPath c v) U V s x := by
  dsimp only
  let Traj : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let u : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 x
  let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
  obtain ⟨hsol, huM, hu2, hv2⟩ :=
    wholeLineCauchyBUCMildFixedPoint_positive_window_slice_data
      (c := c) p hM hT ha hab hbT u₀ hsmall hstrip
  have hU2 : ContDiff ℝ 2 U := hreg.U_contDiff_two hTW
  have hV2 : ContDiff ℝ 2 V := hreg.V_contDiff_two hTW
  have hUwM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M := by
    intro x
    exact ⟨(hbound.pos x).le, (hbound.le_MChi x).trans hMChi⟩
  have hstripWindow : ∀ s ∈ Set.Icc a b, ∀ x,
      (wholeLineBUCTrajectoryExtend hT Traj s).1 x ∈
        Set.Icc (0 : ℝ) M := by
    intro s hs x
    have hsT : s ∈ Set.Icc (0 : ℝ) T :=
      ⟨ha.le.trans hs.1, hs.2.trans hbT.le⟩
    rw [wholeLineBUCTrajectoryExtend_eq hT Traj hsT]
    exact hstrip ⟨s, hsT⟩ x
  obtain ⟨alpha, H, halpha, halpha1, hH, hholderRaw⟩ :=
    exists_canonicalGeneratorForcingRaw_time_holder_positive_window
      p c hM hT ha hab hbT.le u₀ hsmall
        (theta := (1 / 2 : ℝ)) (zeta := (1 / 4 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hstrip U V
  obtain ⟨D, hD, hrawBound⟩ :=
    exists_canonicalGeneratorForcingRaw_uniform_bound_positive_window
      p c hM hT ha hab hbT.le u₀ hsmall
        (theta := (1 / 2 : ℝ)) (zeta := (1 / 4 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hstrip U V hUwM hFD hwaveFlux
  have hrawCont : ∀ s ∈ Set.Icc a b,
      Continuous (canonicalGeneratorForcingRaw
        p c hM hT Traj U V s) := by
    intro s hs
    have hs0 : 0 < s := ha.trans_le hs.1
    have hsT : s < T := hs.2.trans_lt hbT
    have hF0 := weightedGeneratorForcing_continuous_of_classical_slices
      p (eta := (0 : ℝ)) hsol hs0 hsT hTW (hu2 s hs) (hv2 s hs) hU2 hV2
    apply hF0.congr
    intro x
    have hfactor := canonicalGeneratorForcingRaw_exp_eq_weighted
      (eta := (0 : ℝ)) (c := c) p hM hT Traj U V
        (hstripWindow s hs) x
    simpa only [zero_mul, Real.exp_zero, one_mul, u, v, Traj] using hfactor.symm
  have hholder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
      |s - t| ≤ 1 →
      |canonicalGeneratorForcingRaw p c hM hT Traj U V s x -
          canonicalGeneratorForcingRaw p c hM hT Traj U V t x| ≤
        H * |s - t| ^ alpha := by
    intro s hs t ht x hst
    have hraw := hholderRaw s hs t ht x (by simpa [abs_sub_comm] using hst)
    simpa only [Traj, abs_sub_comm] using hraw
  have hrawJoint : Measurable (Function.uncurry
      (canonicalGeneratorForcingRawPositiveWindowClamped
        p c hM hT Traj U V hab)) := by
    exact (measurable_uncurry_projIcc_of_local_rpow_holder
              hab halpha hH (fun q hq => (hrawCont q hq).measurable) hholder)
  have hweightedJoint : Measurable (Function.uncurry
      (weightedGeneratorForcingPositiveWindowClamped
        p eta c hM hT Traj U V hab)) := by
    have hexp : Measurable (fun z : ℝ × ℝ => Real.exp (eta * z.2)) := by
      fun_prop
    exact hexp.mul hrawJoint
  refine ⟨alpha, H, D, halpha, halpha1, hH, hD, hrawCont, hholder,
    ?_, hrawJoint, hweightedJoint, ?_⟩
  · intro s hs x
    simpa only [Traj] using hrawBound s hs x
  · intro s hs x
    simp only [weightedGeneratorForcingPositiveWindowClamped,
      canonicalGeneratorForcingRawPositiveWindowClamped,
      Set.projIcc_of_mem hab hs]
    simpa only [u, v, Traj] using
      (canonicalGeneratorForcingRaw_exp_eq_weighted
        (eta := eta) (c := c) p hM hT Traj U V
          (hstripWindow s hs) x)
/-- Canonical pointwise data needed by the local exact-generator energy
consumer.  Besides the classical slices, this packages joint measurability
of the weighted population, slice measurability of the physical forcing,
and the ordinary material-time derivative at every point of the closed
positive window. -/
theorem wholeLineCauchyBUCMildFixedPoint_positive_window_pointwise_data
    (p : CMParams) {M T a b eta c : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let u : ℝ → ℝ → ℝ := fun s x =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 x
    let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
    IsClassicalSolution p T u v ∧
      (∀ s ∈ Set.Icc a b, ∀ x,
        coMovingPath c u s x ∈ Set.Icc (0 : ℝ) M) ∧
      (∀ s ∈ Set.Icc a b, ContDiff ℝ 2 (coMovingPath c u s)) ∧
      (∀ s ∈ Set.Icc a b, ContDiff ℝ 2 (coMovingPath c v s)) ∧
      Measurable (Function.uncurry
        (weightedPopulation eta (coMovingPath c u) U)) ∧
      (∀ s ∈ Set.Icc a b,
        AEStronglyMeasurable
          (weightedPopulation eta (coMovingPath c u) U s) volume) ∧
      (∀ s ∈ Set.Icc a b,
        AEStronglyMeasurable
          (weightedGeneratorForcing p eta
            (coMovingPath c u) (coMovingPath c v) U V s) volume) ∧
      ∀ s ∈ Set.Icc a b, ∀ x,
        HasDerivAt
          (fun q => weightedPopulation eta (coMovingPath c u) U q x)
          (weightedPopulationT eta
            (coMovingMaterialTime c u) s x) s := by
  dsimp only
  let Traj : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let u : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 x
  let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
  obtain ⟨hsol, huM, hu2, hv2⟩ :=
    wholeLineCauchyBUCMildFixedPoint_positive_window_slice_data
      (c := c) p hM hT ha hab hbT u₀ hsmall hstrip
  have hU2 : ContDiff ℝ 2 U := hreg.U_contDiff_two hTW
  have hV2 : ContDiff ℝ 2 V := hreg.V_contDiff_two hTW
  have hWjointCont : Continuous (fun z : ℝ × ℝ =>
      weightedPopulation eta (coMovingPath c u) U z.1 z.2) := by
    have heval : Continuous (fun q : WholeLineBUC × ℝ => q.1.1 q.2) := by
      fun_prop
    have hdynamic : Continuous (fun z : ℝ × ℝ =>
        (wholeLineBUCTrajectoryExtend hT Traj z.1).1
          (z.2 + c * z.1)) := by
      exact heval.comp (Continuous.prodMk
        ((wholeLineBUCTrajectoryExtend_continuous hT Traj).comp continuous_fst)
        (continuous_snd.add (continuous_const.mul continuous_fst)))
    have hwave : Continuous (fun z : ℝ × ℝ => U z.2) :=
      hreg.U_cont.comp continuous_snd
    have hexp : Continuous (fun z : ℝ × ℝ => Real.exp (eta * z.2)) := by
      fun_prop
    exact hexp.mul (hdynamic.sub hwave)
  have hWjoint : Measurable (Function.uncurry
      (weightedPopulation eta (coMovingPath c u) U)) := by
    exact hWjointCont.measurable
  have hWmeas : ∀ s ∈ Set.Icc a b,
      AEStronglyMeasurable
        (weightedPopulation eta (coMovingPath c u) U s) volume := by
    intro s hs
    exact hWjoint.of_uncurry_left.aestronglyMeasurable
  have hFmeas : ∀ s ∈ Set.Icc a b,
      AEStronglyMeasurable
        (weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V s) volume := by
    intro s hs
    exact (weightedGeneratorForcing_continuous_of_classical_slices
      p hsol (ha.trans_le hs.1) (hs.2.trans_lt hbT) hTW
        (hu2 s hs) (hv2 s hs) hU2 hV2).aestronglyMeasurable
  have hpoint : ∀ s ∈ Set.Icc a b, ∀ x,
      HasDerivAt
        (fun q => weightedPopulation eta (coMovingPath c u) U q x)
        (weightedPopulationT eta
          (coMovingMaterialTime c u) s x) s := by
    intro s hs x
    have hs0 : 0 < s := ha.trans_le hs.1
    have hsT : s < T := hs.2.trans_lt hbT
    let zs : Set.Icc (0 : ℝ) T := ⟨s, hs0.le, hsT.le⟩
    have hjoint := wholeLineCauchyBUCMildFixedPoint_joint_hasFDerivAt_positive
      p hM hT u₀ hsmall zs hs0 hsT
        (theta := (1 / 2 : ℝ)) (eta := (1 / 4 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hstrip (x + c * s)
    apply weightedPopulation_time_hasDerivAt_of_joint
      (η := eta) (c := c) (u := u) (U := U)
    simpa only [u, Traj] using hjoint
  exact ⟨hsol, huM, hu2, hv2, hWjoint, hWmeas, hFmeas, hpoint⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
theorem forcingTimeExponent_pos (p : CMParams) :
    0 < forcingTimeExponent p := by
  unfold forcingTimeExponent
  by_cases hm : p.m = 1
  · rw [if_pos hm]
    norm_num
  · rw [if_neg hm]
    have hm1 : 1 < p.m := lt_of_le_of_ne p.hm (Ne.symm hm)
    have hmin : 0 < min (1 : ℝ) (p.m - 1) :=
      lt_min zero_lt_one (by linarith)
    positivity
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The four corrected lower-order energy densities are exactly the weighted
population multiplied by the named lower-order source. -/
theorem correctedRemainderDensity_eq_population_mul_lowerOrderSource
    (p : CMParams) (eta c : ℝ)
    (u v : ℝ → ℝ → ℝ) (U W Wx Z Zx : ℝ → ℝ) (t x : ℝ) :
    correctedRemainderDensity p eta c u v U W Wx Z Zx t x =
      W x * weightedLowerOrderSource
        p eta c u v U W Wx Z Zx t x := by
  unfold correctedRemainderDensity weightedLowerOrderSource
  ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The square norm of a difference of two `L²` classes is the square
integral of the difference of any chosen pointwise representatives. -/
theorem wholeLineRealL2_norm_sub_sq_eq_integral_sub_sq_of_aeEq
    (Z W : WholeLineRealL2) {f g : ℝ → ℝ}
    (hZ : ((Z : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f)
    (hW : ((W : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] g) :
    ‖Z - W‖ ^ 2 = ∫ x : ℝ, (f x - g x) ^ 2 := by
  apply wholeLineRealL2_norm_sq_eq_integral_sq_of_aeEq
  filter_upwards [Lp.coeFn_sub Z W, hZ, hW] with x hsub hzx hwx
  rw [hsub]
  simp only [Pi.sub_apply, hzx, hwx]
/-- A Hilbert norm-difference estimate transfers to the corresponding
pointwise square-integral estimate. -/
theorem wholeLineIntegral_sub_sq_le_of_norm_sub_le
    (Z W : WholeLineRealL2) {f g : ℝ → ℝ} {A : ℝ}
    (hZ : ((Z : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f)
    (hW : ((W : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] g)
    (hA : 0 ≤ A) (hnorm : ‖Z - W‖ ≤ A) :
    (∫ x : ℝ, (f x - g x) ^ 2) ≤ A ^ 2 := by
  rw [← wholeLineRealL2_norm_sub_sq_eq_integral_sub_sq_of_aeEq Z W hZ hW]
  exact (sq_le_sq₀ (norm_nonneg _) hA).2 hnorm
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A positive power modulus on the physical window makes the time-clamped
canonical trajectory globally continuous.  The metric projection onto the
window is nonexpansive, so the same modulus holds after clamping. -/
theorem wholeLineRealL2PositiveWindowTrajectory_continuous_of_holder
    {a b theta H : ℝ} (hab : a ≤ b) (htheta : 0 < theta) (hH : 0 ≤ H)
    {g : ℝ → ℝ → ℝ}
    (hholder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖wholeLineRealL2PositiveWindowTrajectory hab g s -
          wholeLineRealL2PositiveWindowTrajectory hab g t‖ ≤
        H * |s - t| ^ theta) :
    Continuous (wholeLineRealL2PositiveWindowTrajectory hab g) := by
  apply continuous_of_local_rpow_holder htheta
  · intro s t _hst
    let ps : ℝ := (Set.projIcc a b hab s).1
    let pt : ℝ := (Set.projIcc a b hab t).1
    have hps : ps ∈ Set.Icc a b := (Set.projIcc a b hab s).2
    have hpt : pt ∈ Set.Icc a b := (Set.projIcc a b hab t).2
    have hproj : |ps - pt| ≤ |s - t| := by
      have hraw := (LipschitzWith.projIcc hab).dist_le_mul s t
      have hsimpa := hraw; simp only [NNReal.coe_one, one_mul, Real.dist_eq, ps, pt] at hsimpa ⊢;
      exact hsimpa
    have hbase := hholder ps hps pt hpt
    have hpow : |ps - pt| ^ theta ≤ |s - t| ^ theta :=
      Real.rpow_le_rpow (abs_nonneg _) hproj htheta.le
    calc
      ‖wholeLineRealL2PositiveWindowTrajectory hab g s -
          wholeLineRealL2PositiveWindowTrajectory hab g t‖ =
        ‖wholeLineRealL2PositiveWindowTrajectory hab g ps -
          wholeLineRealL2PositiveWindowTrajectory hab g pt‖ := by
            simp only [wholeLineRealL2PositiveWindowTrajectory, ps, pt,
              Set.projIcc_of_mem hab hps, Set.projIcc_of_mem hab hpt]
      _ ≤ H * |ps - pt| ^ theta := hbase
      _ ≤ H * |s - t| ^ theta := mul_le_mul_of_nonneg_left hpow hH
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- At zero sensitivity the physical generator forcing is exactly the
weighted logistic reaction difference. -/
theorem weightedGeneratorForcing_eq_weightedReactionDifference_of_chi_zero
    (p : CMParams) (hchi : p.χ = 0) (eta : ℝ)
    (u v : ℝ → ℝ → ℝ) (U V : ℝ → ℝ) (t x : ℝ) :
    weightedGeneratorForcing p eta u v U V t x =
      weightedReactionDifference p eta (u t) U x := by
  simp [weightedGeneratorForcing, weightedReactionDifference, hchi]
/-- Static exact-weight `L2` data for the zero-sensitivity physical forcing.
The bound is the ordinary bounded-set Lipschitz bound for the reaction map. -/
theorem weightedGeneratorForcing_chi_zero_l2_data
    (p : CMParams) (hchi : p.χ = 0) {M eta t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hM : 0 ≤ M)
    (hu : IsCUnifBdd (u t)) (hU : IsCUnifBdd U)
    (huM : ∀ x, u t x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |u t x - U x| ^ 2)) :
    Integrable (fun x : ℝ =>
        weightedGeneratorForcing p eta u v U V t x ^ 2) ∧
      (∫ x : ℝ, weightedGeneratorForcing p eta u v U V t x ^ 2) ≤
        reactionLip p.α M ^ 2 *
          ∫ x : ℝ, Real.exp (2 * eta * x) * |u t x - U x| ^ 2 := by
  simpa only [weightedGeneratorForcing_eq_weightedReactionDifference_of_chi_zero
    p hchi eta u v U V t] using
    (weighted_reaction_difference_L2eta_bounded
      p hM hu hU huM hUM hclose)
/-- The difference of two zero-sensitivity forcing slices is the weighted
reaction difference of the two population slices; the stationary wave term
cancels. -/
theorem weightedGeneratorForcing_sub_eq_weightedReactionDifference_of_chi_zero
    (p : CMParams) (hchi : p.χ = 0) (eta : ℝ)
    (u v : ℝ → ℝ → ℝ) (U V : ℝ → ℝ) (s t x : ℝ) :
    weightedGeneratorForcing p eta u v U V s x -
        weightedGeneratorForcing p eta u v U V t x =
      weightedReactionDifference p eta (u s) (u t) x := by
  rw [weightedGeneratorForcing_eq_weightedReactionDifference_of_chi_zero
      p hchi eta u v U V s,
    weightedGeneratorForcing_eq_weightedReactionDifference_of_chi_zero
      p hchi eta u v U V t]
  unfold weightedReactionDifference
  ring
/-- A weighted-population square modulus transfers directly to the physical
zero-sensitivity forcing. -/
theorem weightedGeneratorForcing_chi_zero_sub_l2_data
    (p : CMParams) (hchi : p.χ = 0) {M eta s t C rho : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hM : 0 ≤ M)
    (hus : IsCUnifBdd (u s)) (hut : IsCUnifBdd (u t))
    (husM : ∀ x, u s x ∈ Set.Icc (0 : ℝ) M)
    (hutM : ∀ x, u t x ∈ Set.Icc (0 : ℝ) M)
    (hWdiff : Integrable (fun x : ℝ =>
      (weightedPopulation eta u U s x -
        weightedPopulation eta u U t x) ^ 2))
    (hWbound : (∫ x : ℝ,
      (weightedPopulation eta u U s x -
        weightedPopulation eta u U t x) ^ 2) ≤ C * rho ^ 2) :
    Integrable (fun x : ℝ =>
      (weightedGeneratorForcing p eta u v U V s x -
        weightedGeneratorForcing p eta u v U V t x) ^ 2) ∧
      (∫ x : ℝ,
        (weightedGeneratorForcing p eta u v U V s x -
          weightedGeneratorForcing p eta u v U V t x) ^ 2) ≤
        reactionLip p.α M ^ 2 * (C * rho ^ 2) := by
  have hweight : ∀ x : ℝ,
      (weightedPopulation eta u U s x -
          weightedPopulation eta u U t x) ^ 2 =
        Real.exp (2 * eta * x) * |u s x - u t x| ^ 2 := by
    intro x
    unfold weightedPopulation
    rw [show
        Real.exp (eta * x) * (u s x - U x) -
            Real.exp (eta * x) * (u t x - U x) =
          Real.exp (eta * x) * (u s x - u t x) by ring,
      mul_pow, sq_abs]
    rw [show Real.exp (eta * x) ^ 2 = Real.exp (2 * eta * x) by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring]
  have hclose : Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |u s x - u t x| ^ 2) := by
    refine hWdiff.congr (Eventually.of_forall fun x => hweight x)
  have hraw := weighted_reaction_difference_L2eta_bounded
    p hM hus hut husM hutM hclose
  have hident : (∫ x : ℝ,
      Real.exp (2 * eta * x) * |u s x - u t x| ^ 2) =
      ∫ x : ℝ,
        (weightedPopulation eta u U s x -
          weightedPopulation eta u U t x) ^ 2 := by
    apply integral_congr_ae
    filter_upwards with x
    exact (hweight x).symm
  constructor
  · refine hraw.1.congr (Eventually.of_forall fun x => ?_)
    change weightedReactionDifference p eta (u s) (u t) x ^ 2 =
      (weightedGeneratorForcing p eta u v U V s x -
        weightedGeneratorForcing p eta u v U V t x) ^ 2
    rw [weightedGeneratorForcing_sub_eq_weightedReactionDifference_of_chi_zero
      p hchi eta u v U V s t x]
  · rw [show (∫ x : ℝ,
        (weightedGeneratorForcing p eta u v U V s x -
          weightedGeneratorForcing p eta u v U V t x) ^ 2) =
        ∫ x : ℝ, weightedReactionDifference p eta (u s) (u t) x ^ 2 by
      apply integral_congr_ae
      filter_upwards with x
      rw [weightedGeneratorForcing_sub_eq_weightedReactionDifference_of_chi_zero
        p hchi eta u v U V s t x]]
    calc
      _ ≤ reactionLip p.α M ^ 2 *
          ∫ x : ℝ, Real.exp (2 * eta * x) * |u s x - u t x| ^ 2 :=
        hraw.2
      _ = reactionLip p.α M ^ 2 *
          ∫ x : ℝ,
            (weightedPopulation eta u U s x -
              weightedPopulation eta u U t x) ^ 2 := by rw [hident]
      _ ≤ reactionLip p.α M ^ 2 * (C * rho ^ 2) := by
        gcongr
/-- At zero sensitivity, continuity of the two population profiles is enough
for strong measurability of the physical generator forcing.  In particular,
no regularity of either signal profile is used. -/
theorem weightedGeneratorForcing_chi_zero_aestronglyMeasurable
    (p : CMParams) (hchi : p.χ = 0) (eta : ℝ)
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ} {t : ℝ}
    (hu : IsCUnifBdd (u t)) (hU : IsCUnifBdd U) :
    AEStronglyMeasurable
      (weightedGeneratorForcing p eta u v U V t) volume := by
  have hru : Continuous (fun x => reactionFun p.α (u t x)) :=
    (continuous_reactionFun (zero_le_one.trans p.hα)).comp hu.1
  have hrU : Continuous (fun x => reactionFun p.α (U x)) :=
    (continuous_reactionFun (zero_le_one.trans p.hα)).comp hU.1
  have hexp : Continuous (fun x : ℝ => Real.exp (eta * x)) := by
    fun_prop
  have hreact : AEStronglyMeasurable
      (weightedReactionDifference p eta (u t) U) volume := by
    exact (hexp.mul (hru.sub hrU)).aestronglyMeasurable
  refine hreact.congr (Eventually.of_forall fun x => ?_)
  exact
    (weightedGeneratorForcing_eq_weightedReactionDifference_of_chi_zero
      p hchi eta u v U V t x).symm
/-- Natural positive-window forcing data for `chi = 0`.

The only time modulus assumed is the exact-weight population modulus.  The
result supplies, in one bundle, the uniform scalar `L2` estimate, a Holder
modulus and global continuity for the time-clamped canonical Hilbert
trajectory, and its almost-everywhere identification with the physical
forcing on the window.  These are precisely the forcing-side inputs of the
exact-generator restart window. -/
theorem
    exists_weightedGeneratorForcingNaturalPositiveWindowL2Trajectory_chi_zero_data
    (p : CMParams) (hchi : p.χ = 0)
    {M eta c a b theta EW HW : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (htheta : 0 < theta)
    (huC : ∀ q ∈ Set.Icc a b, IsCUnifBdd (coMovingPath c u q))
    (hUC : IsCUnifBdd U)
    (huM : ∀ q ∈ Set.Icc a b, ∀ x,
      coMovingPath c u q x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hclose : ∀ q ∈ Set.Icc a b, Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) * |coMovingPath c u q x - U x| ^ 2))
    (hclose_le : ∀ q ∈ Set.Icc a b,
      (∫ x : ℝ, Real.exp (2 * eta * x) *
        |coMovingPath c u q x - U x| ^ 2) ≤ EW ^ 2)
    (hWdiff : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      Integrable (fun x : ℝ =>
        (weightedPopulation eta (coMovingPath c u) U s x -
          weightedPopulation eta (coMovingPath c u) U t x) ^ 2))
    (hWdiff_le : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      (∫ x : ℝ,
        (weightedPopulation eta (coMovingPath c u) U s x -
          weightedPopulation eta (coMovingPath c u) U t x) ^ 2) ≤
        HW ^ 2 * (|s - t| ^ theta) ^ 2) :
    let F : ℝ → WholeLineRealL2 :=
      weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
        p eta c u v U V hab
    ∃ H : ℝ, 0 ≤ H ∧
      (∀ q ∈ Set.Icc a b,
        Integrable (fun x : ℝ =>
          weightedGeneratorForcing p eta
            (coMovingPath c u) (coMovingPath c v) U V q x ^ 2) ∧
        (∫ x : ℝ, weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V q x ^ 2) ≤
            reactionLip p.α M ^ 2 * EW ^ 2) ∧
      (∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        ‖F s - F t‖ ≤ H * |s - t| ^ theta) ∧
      Continuous F ∧
      (∀ q ∈ Set.Icc a b,
        (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
          weightedGeneratorForcing p eta
            (coMovingPath c u) (coMovingPath c v) U V q)) := by
  dsimp only
  let g : ℝ → ℝ → ℝ :=
    weightedGeneratorForcing p eta
      (coMovingPath c u) (coMovingPath c v) U V
  have hg_meas : ∀ q ∈ Set.Icc a b,
      AEStronglyMeasurable (g q) volume := by
    intro q hq
    exact weightedGeneratorForcing_chi_zero_aestronglyMeasurable
      p hchi eta (huC q hq) hUC
  have hg_data : ∀ q ∈ Set.Icc a b,
      Integrable (fun x : ℝ => g q x ^ 2) ∧
        (∫ x : ℝ, g q x ^ 2) ≤
          reactionLip p.α M ^ 2 * EW ^ 2 := by
    intro q hq
    have hraw := weightedGeneratorForcing_chi_zero_l2_data
      p hchi (u := coMovingPath c u) (v := coMovingPath c v)
        (U := U) (V := V) hM (huC q hq) hUC (huM q hq) hUM
        (hclose q hq)
    exact ⟨hraw.1, hraw.2.trans (by
      gcongr
      exact hclose_le q hq)⟩
  have hg_sq : ∀ q ∈ Set.Icc a b,
      Integrable (fun x : ℝ => g q x ^ 2) :=
    fun q hq => (hg_data q hq).1
  let C : ℝ := reactionLip p.α M ^ 2 * HW ^ 2
  let H : ℝ := Real.sqrt C
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hholder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖wholeLineRealL2PositiveWindowTrajectory hab g s -
          wholeLineRealL2PositiveWindowTrajectory hab g t‖ ≤
        H * |s - t| ^ theta := by
    intro s hs t ht
    have hraw := weightedGeneratorForcing_chi_zero_sub_l2_data
      p hchi (u := coMovingPath c u) (v := coMovingPath c v)
        (U := U) (V := V) hM (huC s hs) (huC t ht)
        (huM s hs) (huM t ht)
        (hWdiff s hs t ht) (hWdiff_le s hs t ht)
    apply
      wholeLineRealL2PositiveWindowTrajectory_norm_sub_le_of_integral_sub_sq_le_modulus
        hab hg_meas hg_sq hs ht hC (Real.rpow_nonneg (abs_nonneg _) _)
    calc
      (∫ x : ℝ, (g s x - g t x) ^ 2) ≤
          reactionLip p.α M ^ 2 *
            (HW ^ 2 * (|s - t| ^ theta) ^ 2) := hraw.2
      _ = C * (|s - t| ^ theta) ^ 2 := by
        dsimp only [C]
        ring
  refine ⟨H, hH, hg_data, hholder, ?_, ?_⟩
  · exact wholeLineRealL2PositiveWindowTrajectory_continuous_of_holder
      hab htheta hH hholder
  · intro q hq
    exact wholeLineRealL2PositiveWindowTrajectory_coe_ae_of_mem
      hab hg_meas hg_sq hq
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Once the exact state restart and the natural `H¹`/forcing Hilbert
trajectories have been realized on a positive window, the canonical BUC mild
fixed point supplies all four regularity inputs used by the weighted energy
identity.  In particular, spatial `C²` regularity and the pointwise material
time derivative are conclusions of the canonical positive-time theory. -/
theorem wholeLineCauchyBUCMildFixedPoint_weightedEnergy_regularHypotheses_of_realized_window
    (p : CMParams) {M T eta c a r t theta H K : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hat : a < t) (htr : t < r) (hrT : r < T)
    (htheta : 0 < theta) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    {X F : ℝ → WholeLineRealL2}
    (hXcont : ContinuousOn X (Set.Icc a r))
    (hFcont : Continuous F)
    (hFbound : ∀ q ∈ Set.Icc a r, ‖F q‖ ≤ K)
    (hFholder : ∀ s ∈ Set.Icc a r, ∀ q ∈ Set.Icc a r,
      ‖F s - F q‖ ≤ H * |s - q| ^ theta)
    (hactual :
      let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
      let u : ℝ → ℝ → ℝ := fun s x =>
        (wholeLineBUCTrajectoryExtend hT Traj s).1 x
      ∀ q ∈ Set.Icc a r,
        wholeLineRealL2Total
            (weightedPopulation eta (coMovingPath c u) U q) =
          weightedMovingHeatFullGeneratorCandidate eta c a
            (wholeLineRealL2Total
              (weightedPopulation eta (coMovingPath c u) U a)) F q)
    (hclose :
      let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
      let u : ℝ → ℝ → ℝ := fun s x =>
        (wholeLineBUCTrajectoryExtend hT Traj s).1 x
      ∀ q ∈ Set.Ioo a r, Integrable (fun x =>
        Real.exp (2 * eta * x) *
          |coMovingPath c u q x - U x| ^ 2))
    (hWx2 :
      let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
      let u : ℝ → ℝ → ℝ := fun s x =>
        (wholeLineBUCTrajectoryExtend hT Traj s).1 x
      ∀ q ∈ Set.Ioo a r, Integrable (fun x =>
        weightedPopulationX eta (coMovingPath c u) U q x ^ 2))
    (hXrep :
      let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
      let u : ℝ → ℝ → ℝ := fun s x =>
        (wholeLineBUCTrajectoryExtend hT Traj s).1 x
      ∀ q ∈ Set.Ioo a r,
        (((X q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
          weightedPopulationX eta (coMovingPath c u) U q))
    (hFrep :
      let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
      let u : ℝ → ℝ → ℝ := fun s x =>
        (wholeLineBUCTrajectoryExtend hT Traj s).1 x
      let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
      ∀ q ∈ Set.Ioo a r,
        (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
          weightedGeneratorForcing p eta
            (coMovingPath c u) (coMovingPath c v) U V q)) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let u : ℝ → ℝ → ℝ := fun s x =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 x
    ContDiff ℝ 2 (coMovingPath c u t) ∧
      HasDerivAt (weightedHalfEnergy eta c u U)
        (∫ x : ℝ,
          weightedPopulation eta (coMovingPath c u) U t x *
            weightedPopulationT eta
              (coMovingMaterialTime c u) t x) t ∧
      Integrable (fun x =>
        weightedPopulation eta (coMovingPath c u) U t x *
          weightedPopulationXX eta (coMovingPath c u) U t x) ∧
      Integrable (fun x =>
        weightedPopulationX eta (coMovingPath c u) U t x ^ 2) := by
  dsimp only at hactual hclose hWx2 hXrep hFrep ⊢
  let Traj : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let u : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 x
  obtain ⟨hsol, hu, hu2, hv2, _hWjoint, _hWmeas, _hFmeas, hpoint⟩ :=
    wholeLineCauchyBUCMildFixedPoint_positive_window_pointwise_data
      p hM hT ha (show a ≤ r from (hat.trans htr).le) hrT
        u₀ hsmall hstrip hTW hreg
  exact weightedEnergy_regularHypotheses_of_realized_candidate_window
    p ha hat htr hrT htheta hH hK hsol hTW
      (hreg.U_contDiff_two hTW) (hreg.V_contDiff_two hTW)
      hXcont hFcont hFbound hFholder hactual
      (fun q hq x => (hu q ⟨hq.1.le, hq.2.le⟩ x).1)
      (fun q hq => hu2 q ⟨hq.1.le, hq.2.le⟩)
      (fun q hq => hv2 q ⟨hq.1.le, hq.2.le⟩)
      hclose hWx2 hXrep hFrep
      (fun q hq x => hpoint q ⟨hq.1.le, hq.2.le⟩ x)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Sharp one-sided logistic pairing on the nonnegative half-line. -/
theorem reactionFun_sub_mul_sub_le_sq_of_nonneg
    {α a b : ℝ} (hα : 1 ≤ α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a - b) * (reactionFun α a - reactionFun α b) ≤ (a - b) ^ 2 := by
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  have hmonotoneProduct :
      0 ≤ (a - b) * (a * a ^ α - b * b ^ α) := by
    by_cases hab : a ≤ b
    · have hpow : a ^ α ≤ b ^ α :=
        Real.rpow_le_rpow ha hab hα0
      have hprod : a * a ^ α ≤ b * b ^ α :=
        mul_le_mul hab hpow (Real.rpow_nonneg ha _) hb
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr hab) (sub_nonpos.mpr hprod)
    · have hba : b ≤ a := le_of_not_ge hab
      have hpow : b ^ α ≤ a ^ α :=
        Real.rpow_le_rpow hb hba hα0
      have hprod : b * b ^ α ≤ a * a ^ α :=
        mul_le_mul hba hpow (Real.rpow_nonneg hb _) ha
      exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hprod)
  have hid :
      (a - b) * (reactionFun α a - reactionFun α b) =
        (a - b) ^ 2 - (a - b) * (a * a ^ α - b * b ^ α) := by
    unfold reactionFun
    ring
  rw [hid]
  linarith
/-- Sharp zero-sensitivity remainder estimate.  The old bounded-box estimate
is used only for integrability; its `reactionLip` coefficient is discarded.
-/
theorem correctedRemainderIntegral_le_chi_zero_sharp
    (p : CMParams) (hchi : p.χ = 0) {M T eta c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hM : 0 ≤ M)
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (huM : ∀ x, coMovingPath c u t x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |coMovingPath c u t x - U x| ^ 2)) :
    let W := weightedPopulation eta (coMovingPath c u) U t
    let R := correctedRemainderDensity p eta c
      (coMovingPath c u) (coMovingPath c v) U W
      (weightedPopulationX eta (coMovingPath c u) U t)
      (weightedSignal eta (coMovingPath c v) V t)
      (weightedSignalX eta (coMovingPath c v) V t) t
    Integrable R ∧
      (∫ x : ℝ, R x) ≤
        (eta ^ 2 - c * eta + 1) * ∫ x : ℝ, W x ^ 2 := by
  dsimp only
  let W : ℝ → ℝ :=
    weightedPopulation eta (coMovingPath c u) U t
  let F : ℝ → ℝ := weightedGeneratorForcing p eta
    (coMovingPath c u) (coMovingPath c v) U V t
  let R : ℝ → ℝ := correctedRemainderDensity p eta c
    (coMovingPath c u) (coMovingPath c v) U W
    (weightedPopulationX eta (coMovingPath c u) U t)
    (weightedSignal eta (coMovingPath c v) V t)
    (weightedSignalX eta (coMovingPath c v) V t) t
  obtain ⟨hR, _hcoarse⟩ :=
    correctedRemainderIntegral_le_chi_zero
      p hchi hM hsol ht0 htT hTW hu2 hv2 hU2 hV2 huM hUM hclose
  have hW2 : Integrable (fun x => W x ^ 2) := by
    dsimp only [W]
    exact weightedPopulation_sq_integrable_of_weighted_difference hclose
  have hWFpoint : ∀ x, W x * F x ≤ W x ^ 2 := by
    intro x
    have hpair := reactionFun_sub_mul_sub_le_sq_of_nonneg
      p.hα (huM x).1 (hUM x).1
    rw [show F x = weightedReactionDifference p eta
        (coMovingPath c u t) U x by
      exact
        weightedGeneratorForcing_eq_weightedReactionDifference_of_chi_zero
          p hchi eta (coMovingPath c u) (coMovingPath c v) U V t x]
    dsimp only [W]
    unfold weightedPopulation weightedReactionDifference
    calc
      (Real.exp (eta * x) * (coMovingPath c u t x - U x)) *
          (Real.exp (eta * x) *
            (reactionFun p.α (coMovingPath c u t x) -
              reactionFun p.α (U x))) =
        Real.exp (eta * x) ^ 2 *
          ((coMovingPath c u t x - U x) *
            (reactionFun p.α (coMovingPath c u t x) -
              reactionFun p.α (U x))) := by ring
      _ ≤ Real.exp (eta * x) ^ 2 *
          (coMovingPath c u t x - U x) ^ 2 :=
        mul_le_mul_of_nonneg_left hpair (sq_nonneg _)
      _ = (Real.exp (eta * x) *
          (coMovingPath c u t x - U x)) ^ 2 := by ring
  have hpoint : ∀ x, R x ≤
      (eta ^ 2 - c * eta + 1) * W x ^ 2 := by
    intro x
    have hsource :=
      weightedLowerOrderSource_sub_growth_eq_generatorForcing
        p (eta := eta) (c := c) hsol ht0 htT hTW
          (huM x).1 (hTW.U_pos x).le
          (hu2.of_le (by norm_num)) hv2
          (hU2.of_le (by norm_num)) hV2
    have hReq : R x = W x * F x +
        (eta ^ 2 - c * eta) * W x ^ 2 := by
      rw [show R x = W x * weightedLowerOrderSource p eta c
            (coMovingPath c u) (coMovingPath c v) U W
            (weightedPopulationX eta (coMovingPath c u) U t)
            (weightedSignal eta (coMovingPath c v) V t)
            (weightedSignalX eta (coMovingPath c v) V t) t x by
        simpa only [R] using
          correctedRemainderDensity_eq_population_mul_lowerOrderSource
            p eta c (coMovingPath c u) (coMovingPath c v) U W
              (weightedPopulationX eta (coMovingPath c u) U t)
              (weightedSignal eta (coMovingPath c v) V t)
              (weightedSignalX eta (coMovingPath c v) V t) t x]
      rw [show weightedLowerOrderSource p eta c
            (coMovingPath c u) (coMovingPath c v) U W
            (weightedPopulationX eta (coMovingPath c u) U t)
            (weightedSignal eta (coMovingPath c v) V t)
            (weightedSignalX eta (coMovingPath c v) V t) t x =
          F x + (eta ^ 2 - c * eta) * W x by
        dsimp only [F, W]
        linarith [hsource]]
      ring
    rw [hReq]
    nlinarith [hWFpoint x]
  refine ⟨hR, ?_⟩
  calc
    (∫ x : ℝ, R x) ≤ ∫ x : ℝ,
        (eta ^ 2 - c * eta + 1) * W x ^ 2 :=
      integral_mono_ae hR
        (hW2.const_mul (eta ^ 2 - c * eta + 1))
        (Eventually.of_forall hpoint)
    _ = (eta ^ 2 - c * eta + 1) * ∫ x : ℝ, W x ^ 2 := by
      rw [integral_const_mul]
/-- Sharp zero-sensitivity core energy inequality. -/
theorem weightedEnergy_deriv_le_chi_zero_sharp_of_coreIntegrability
    (p : CMParams) (hchi : p.χ = 0) {M T eta c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hM : 0 ≤ M)
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (huM : ∀ x, coMovingPath c u t x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |coMovingPath c u t x - U x| ^ 2))
    (hhalf : HasDerivAt (weightedHalfEnergy eta c u U)
      (∫ x, weightedPopulation eta (coMovingPath c u) U t x *
        weightedPopulationT eta
          (coMovingMaterialTime c u) t x) t)
    (hdiff_int : Integrable (fun x =>
      weightedPopulation eta (coMovingPath c u) U t x *
        weightedPopulationXX eta (coMovingPath c u) U t x))
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2)) :
    deriv (weightedEnergy eta c u U) t ≤
      2 * (eta ^ 2 - c * eta + 1) *
        weightedEnergy eta c u U t := by
  let W : ℝ → ℝ :=
    weightedPopulation eta (coMovingPath c u) U t
  have hW2 : Integrable (fun x => W x ^ 2) := by
    dsimp only [W]
    exact weightedPopulation_sq_integrable_of_weighted_difference hclose
  obtain ⟨hdrift_int, hdiff_decay_bot, hdiff_decay_top,
      hdrift_decay_bot, hdrift_decay_top⟩ :=
    weightedPopulation_spatial_product_data hu2 hU2
      hW2 hWx2 hdiff_int
  obtain ⟨hrem_int, hrem_le⟩ :=
    correctedRemainderIntegral_le_chi_zero_sharp
      p hchi hM hsol ht0 htT hTW hu2 hv2 hU2 hV2 huM hUM hclose
  have hpoint := correctedWeightedDensity_identity_of_classical p
    (η := eta) hsol ht0 htT hTW (fun x => (huM x).1)
      (hu2.of_le (by norm_num)) hv2
      (hU2.of_le (by norm_num)) hV2
  have hpde := correctedWeightedTimeIntegral_eq p hpoint
    hdiff_int hdrift_int hrem_int
  have hgrad_int : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x *
        weightedPopulationX eta (coMovingPath c u) U t x) := by
    simpa only [pow_two] using hWx2
  have hdiff := weightedPopulation_diffusion_ibp hu2 hU2
    hdiff_int hgrad_int hdiff_decay_bot hdiff_decay_top
  have hdrift := weightedPopulation_driftIntegral_eq_zero
    (hu2.of_le (by norm_num)) (hU2.of_le (by norm_num)) hdrift_int
    hdrift_decay_bot hdrift_decay_top
  have hgrad_nonneg : 0 ≤ ∫ x,
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hrem_le' :
      (∫ x, correctedRemainderDensity p eta c
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation eta (coMovingPath c u) U t)
        (weightedPopulationX eta (coMovingPath c u) U t)
        (weightedSignal eta (coMovingPath c v) V t)
        (weightedSignalX eta (coMovingPath c v) V t) t x) ≤
      (1 / 2 : ℝ) * (∫ x,
        weightedPopulationX eta (coMovingPath c u) U t x ^ 2) +
      (eta ^ 2 - c * eta + 1) * (∫ x, W x ^ 2) := by
    linarith
  have hhalf_le := correctedHalfEnergy_deriv_le_of_remainder
    hhalf.deriv hpde hdiff hdrift hrem_le' hgrad_nonneg
  rw [hhalf.deriv] at hhalf_le
  apply weightedEnergy_deriv_le_of_half hhalf
  simpa only [W] using hhalf_le
/-- Sharp canonical positive-window producer from a realized Hilbert restart.
The window construction is unchanged; only the final logistic pairing is
strengthened from the bounded-box Lipschitz constant to one. -/
theorem
    wholeLineCauchyBUCMildFixedPoint_weightedEnergy_data_chi_zero_sharp_of_realized_window
    (p : CMParams) (hchi : p.χ = 0)
    {M T eta c a r t theta EW HW : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hat : a < t) (htr : t < r) (hrT : r < T)
    (htheta : 0 < theta)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    {X : ℝ → WholeLineRealL2}
    (hXcont : ContinuousOn X (Set.Icc a r))
    (hclose :
      let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
      let u : ℝ → ℝ → ℝ := fun s x =>
        (wholeLineBUCTrajectoryExtend hT Traj s).1 x
      ∀ q ∈ Set.Icc a r, Integrable (fun x =>
        Real.exp (2 * eta * x) * |coMovingPath c u q x - U x| ^ 2))
    (hclose_le :
      let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
      let u : ℝ → ℝ → ℝ := fun s x =>
        (wholeLineBUCTrajectoryExtend hT Traj s).1 x
      ∀ q ∈ Set.Icc a r,
        (∫ x, Real.exp (2 * eta * x) *
          |coMovingPath c u q x - U x| ^ 2) ≤ EW ^ 2)
    (hWdiff :
      let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
      let u : ℝ → ℝ → ℝ := fun s x =>
        (wholeLineBUCTrajectoryExtend hT Traj s).1 x
      ∀ s ∈ Set.Icc a r, ∀ q ∈ Set.Icc a r,
        Integrable (fun x =>
          (weightedPopulation eta (coMovingPath c u) U s x -
            weightedPopulation eta (coMovingPath c u) U q x) ^ 2))
    (hWdiff_le :
      let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
      let u : ℝ → ℝ → ℝ := fun s x =>
        (wholeLineBUCTrajectoryExtend hT Traj s).1 x
      ∀ s ∈ Set.Icc a r, ∀ q ∈ Set.Icc a r,
        (∫ x,
          (weightedPopulation eta (coMovingPath c u) U s x -
            weightedPopulation eta (coMovingPath c u) U q x) ^ 2) ≤
          HW ^ 2 * (|s - q| ^ theta) ^ 2)
    (hactual :
      let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
      let u : ℝ → ℝ → ℝ := fun s x =>
        (wholeLineBUCTrajectoryExtend hT Traj s).1 x
      let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
      let F := weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
        p eta c u v U V (hat.le.trans htr.le)
      ∀ q ∈ Set.Icc a r,
        wholeLineRealL2Total
            (weightedPopulation eta (coMovingPath c u) U q) =
          weightedMovingHeatFullGeneratorCandidate eta c a
            (wholeLineRealL2Total
              (weightedPopulation eta (coMovingPath c u) U a)) F q)
    (hWx2 :
      let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
      let u : ℝ → ℝ → ℝ := fun s x =>
        (wholeLineBUCTrajectoryExtend hT Traj s).1 x
      ∀ q ∈ Set.Ioo a r, Integrable (fun x =>
        weightedPopulationX eta (coMovingPath c u) U q x ^ 2))
    (hXrep :
      let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
      let u : ℝ → ℝ → ℝ := fun s x =>
        (wholeLineBUCTrajectoryExtend hT Traj s).1 x
      ∀ q ∈ Set.Ioo a r,
        (((X q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
          weightedPopulationX eta (coMovingPath c u) U q)) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let u : ℝ → ℝ → ℝ := fun s x =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 x
    DifferentiableAt ℝ (weightedEnergy eta c u U) t ∧
      deriv (weightedEnergy eta c u U) t ≤
        2 * (eta ^ 2 - c * eta + 1) *
          weightedEnergy eta c u U t := by
  dsimp only at hclose hclose_le hWdiff hWdiff_le hactual hWx2 hXrep ⊢
  let Traj : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let u : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 x
  let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
  have har : a ≤ r := (hat.trans htr).le
  have huC : ∀ q ∈ Set.Icc a r, IsCUnifBdd (coMovingPath c u q) := by
    intro q hq
    have hq0 : 0 ≤ q := ha.le.trans hq.1
    let zq : Set.Icc (0 : ℝ) T :=
      ⟨q, hq0, hq.2.trans hrT.le⟩
    have hext : wholeLineBUCTrajectoryExtend hT Traj q = Traj zq :=
      wholeLineBUCTrajectoryExtend_eq hT Traj zq.2
    have huq : IsCUnifBdd (u q) := by
      simpa only [u, hext] using WholeLineBUC.isCUnifBdd (Traj zq)
    exact isCUnifBdd_comp_add_const huq (c * q)
  have hUC : IsCUnifBdd U := by
    refine ⟨hreg.U_cont, ⟨M, fun x => ?_⟩⟩
    rw [abs_of_nonneg (hUM x).1]
    exact (hUM x).2
  have huM : ∀ q ∈ Set.Icc a r, ∀ x,
      coMovingPath c u q x ∈ Set.Icc (0 : ℝ) M := by
    intro q hq x
    have hq0 : 0 ≤ q := ha.le.trans hq.1
    let zq : Set.Icc (0 : ℝ) T :=
      ⟨q, hq0, hq.2.trans hrT.le⟩
    have hext : wholeLineBUCTrajectoryExtend hT Traj q = Traj zq :=
      wholeLineBUCTrajectoryExtend_eq hT Traj zq.2
    simpa only [coMovingPath, u, hext, Traj, zq] using
      hstrip zq (x + c * q)
  let F : ℝ → WholeLineRealL2 :=
    weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
      p eta c u v U V har
  obtain ⟨H, hH, hFdata, hFholder, hFcont, hFrep⟩ :=
    exists_weightedGeneratorForcingNaturalPositiveWindowL2Trajectory_chi_zero_data
      p hchi har hM htheta huC hUC huM hUM hclose hclose_le
        hWdiff hWdiff_le
  let C : ℝ := reactionLip p.α M ^ 2 * EW ^ 2
  let K : ℝ := Real.sqrt C
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hFbound : ∀ q ∈ Set.Icc a r, ‖F q‖ ≤ K := by
    intro q hq
    have hnormsq := wholeLineRealL2_norm_sq_eq_integral_sq_of_aeEq
      (F q) (hFrep q hq)
    have hsquare : ‖F q‖ ^ 2 ≤ K ^ 2 := by
      rw [hnormsq, show K ^ 2 = C by exact Real.sq_sqrt hC]
      exact hFdata q hq |>.2
    exact (sq_le_sq₀ (norm_nonneg _) hK).mp hsquare
  obtain ⟨hu2, hhalf, hdiff, hgrad⟩ :=
    wholeLineCauchyBUCMildFixedPoint_weightedEnergy_regularHypotheses_of_realized_window
      p hM hT ha hat htr hrT htheta hH hK u₀ hsmall hstrip hTW hreg
        hXcont hFcont hFbound hFholder hactual
        (fun q hq => hclose q ⟨hq.1.le, hq.2.le⟩) hWx2 hXrep
        (fun q hq => hFrep q ⟨hq.1.le, hq.2.le⟩)
  obtain ⟨hsol, huMwin, _hu2win, hv2win⟩ :=
    wholeLineCauchyBUCMildFixedPoint_positive_window_slice_data
      (c := c) p hM hT (ha.trans hat) (le_refl t) (htr.trans hrT)
        u₀ hsmall hstrip
  dsimp only at hsol huMwin hv2win
  have huMt : ∀ x, coMovingPath c u t x ∈ Set.Icc (0 : ℝ) M :=
    fun x => huMwin t ⟨le_rfl, le_rfl⟩ x
  have hv2 : ContDiff ℝ 2 (coMovingPath c v t) :=
    hv2win t ⟨le_rfl, le_rfl⟩
  have henergy : HasDerivAt (weightedEnergy eta c u U)
      (2 * ∫ x : ℝ,
        weightedPopulation eta (coMovingPath c u) U t x *
          weightedPopulationT eta
            (coMovingMaterialTime c u) t x) t := by
    exact hhalf.const_mul 2
  refine ⟨henergy.differentiableAt, ?_⟩
  exact weightedEnergy_deriv_le_chi_zero_sharp_of_coreIntegrability
    p hchi hM hsol (ha.trans hat) (htr.trans hrT) hTW hu2 hv2
      (hreg.U_contDiff_two hTW) (hreg.V_contDiff_two hTW) huMt hUM
      (hclose t ⟨hat.le, htr.le⟩) hhalf hdiff hgrad
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
open Chemotaxis

theorem solution
    (p : CMParams) (hchi : p.χ = 0)
    {M T t Blog eta c D E Kflux FD B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ht0 : 0 < t) (htT : t < T)
    (hBlog : 0 ≤ Blog) (heta : 0 < eta)
    (heta_one : eta < 1) (hetaCap : eta < stabilityWeightCap p)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (hMChi : MChi p ≤ M)
    (hlog : ∀ y, |deriv U y / U y| ≤ Blog)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U))
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) x) volume 0 q)
    (hdata_full : Integrable (fun y : ℝ => Real.exp (2 * eta * y) *
      |u₀.1 y - U y| ^ 2)) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let u : ℝ → ℝ → ℝ := fun s x =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 x
    DifferentiableAt ℝ (weightedEnergy eta c u U) t ∧
      deriv (weightedEnergy eta c u U) t ≤
        2 * (eta ^ 2 - c * eta + 1) *
          weightedEnergy eta c u U t := by
  dsimp only
  obtain ⟨L, a, r, R, hL0, hLa, hat, htr, hrR, hRT,
      _hdiamOuter, _hshort⟩ :=
    exists_weightedGeneratorShortWindow
      (eta := eta) (c := c) ht0 htT
  have ha0 : 0 < a := hL0.trans hLa
  have har : a ≤ r := (hat.trans htr).le
  have hrT : r < T := hrR.trans hRT
  have hdiam : r - a ≤ 1 := by linarith
  let Traj : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
  let u : ℝ → ℝ → ℝ := fun s x =>
    (wholeLineBUCTrajectoryExtend hT Traj s).1 x
  let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
  have htrajectory :=
    exists_wholeLineCauchyBUCMildFixedPoint_weighted_population_H1_trajectory_data
      p hM hT hL0 hLa har hrT hdiam hBlog heta heta_one hetaCap
        u₀ hsmall hstrip hc hTW hbound hreg hMChi hlog hD hFD hB
        hUd hUdd hUddcont hflux hfluxd hflux_has hfluxd_cont hreact
        hreact_cont hgrad_int hdata_full
  dsimp only at htrajectory
  obtain ⟨W, X, EW, EWx, HW, HWx, hEW, _hEWx, hHW, _hHWx,
      hWrep, hXrep, hWx2, hWnorm, _hXnorm, hXcont, hWmod, _hXmod⟩ :=
    htrajectory
  obtain ⟨_hsol, huM, _hu2, _hv2, hWjoint, _hWmeas, _hFmeas,
      _hpoint⟩ :=
    wholeLineCauchyBUCMildFixedPoint_positive_window_pointwise_data
      (eta := eta) (c := c) p hM hT ha0 har hrT
        u₀ hsmall hstrip hTW hreg
  have hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M := fun x =>
    ⟨(hTW.U_pos x).le, (hbound.le_MChi x).trans hMChi⟩
  have huC : ∀ q ∈ Set.Icc a r, IsCUnifBdd (coMovingPath c u q) := by
    intro q hq
    have hq0 : 0 ≤ q := ha0.le.trans hq.1
    let zq : Set.Icc (0 : ℝ) T :=
      ⟨q, hq0, hq.2.trans hrT.le⟩
    have hext : wholeLineBUCTrajectoryExtend hT Traj q = Traj zq :=
      wholeLineBUCTrajectoryExtend_eq hT Traj zq.2
    have huq : IsCUnifBdd (u q) := by
      simpa only [u, hext] using WholeLineBUC.isCUnifBdd (Traj zq)
    exact isCUnifBdd_comp_add_const huq (c * q)
  have hUC : IsCUnifBdd U := by
    refine ⟨hreg.U_cont, ⟨M, fun x => ?_⟩⟩
    rw [abs_of_nonneg (hUM x).1]
    exact (hUM x).2
  have hWsq : ∀ q ∈ Set.Icc a r, Integrable (fun x : ℝ =>
      weightedPopulation eta (coMovingPath c u) U q x ^ 2) := by
    intro q hq
    exact integrable_sq_of_wholeLineRealL2_ae_eq (W q) (hWrep q hq)
  have hweight : ∀ q ∈ Set.Icc a r, ∀ x : ℝ,
      weightedPopulation eta (coMovingPath c u) U q x ^ 2 =
        Real.exp (2 * eta * x) *
          |coMovingPath c u q x - U x| ^ 2 := by
    intro q hq x
    unfold weightedPopulation
    rw [mul_pow, sq_abs, pow_two, ← Real.exp_add]
    congr 1
    ring_nf
  have hclose : ∀ q ∈ Set.Icc a r, Integrable (fun x : ℝ =>
      Real.exp (2 * eta * x) *
        |coMovingPath c u q x - U x| ^ 2) := by
    intro q hq
    exact (hWsq q hq).congr
      (Eventually.of_forall fun x => hweight q hq x)
  have hclose_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, Real.exp (2 * eta * x) *
        |coMovingPath c u q x - U x| ^ 2) ≤ EW ^ 2 := by
    intro q hq
    have hnormsq :=
      wholeLineRealL2_norm_sq_eq_integral_sq_of_aeEq (W q) (hWrep q hq)
    calc
      (∫ x : ℝ, Real.exp (2 * eta * x) *
          |coMovingPath c u q x - U x| ^ 2) =
          ∫ x : ℝ,
            weightedPopulation eta (coMovingPath c u) U q x ^ 2 := by
            apply integral_congr_ae
            filter_upwards with x
            exact (hweight q hq x).symm
      _ = ‖W q‖ ^ 2 := hnormsq.symm
      _ ≤ EW ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hEW).2 (hWnorm q hq)
  have hWdiff : ∀ s ∈ Set.Icc a r, ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ =>
        (weightedPopulation eta (coMovingPath c u) U s x -
          weightedPopulation eta (coMovingPath c u) U q x) ^ 2) := by
    intro s hs q hq
    apply integrable_sq_of_wholeLineRealL2_ae_eq (W s - W q)
    filter_upwards [Lp.coeFn_sub (W s) (W q), hWrep s hs, hWrep q hq]
      with x hsub hsx hqx
    rw [hsub]
    simp only [Pi.sub_apply, hsx, hqx, u, Traj]
  have hWdiff_le : ∀ s ∈ Set.Icc a r, ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ,
        (weightedPopulation eta (coMovingPath c u) U s x -
          weightedPopulation eta (coMovingPath c u) U q x) ^ 2) ≤
        HW ^ 2 *
          (|s - q| ^ forcingTimeExponent p) ^ 2 := by
    intro s hs q hq
    have hA : 0 ≤ HW * |s - q| ^ forcingTimeExponent p :=
      mul_nonneg hHW (Real.rpow_nonneg (abs_nonneg _) _)
    have hraw := wholeLineIntegral_sub_sq_le_of_norm_sub_le
      (W s) (W q) (hWrep s hs) (hWrep q hq) hA (hWmod s hs q hq)
    calc
      (∫ x : ℝ,
          (weightedPopulation eta (coMovingPath c u) U s x -
            weightedPopulation eta (coMovingPath c u) U q x) ^ 2) ≤
          (HW * |s - q| ^ forcingTimeExponent p) ^ 2 := hraw
      _ = HW ^ 2 *
          (|s - q| ^ forcingTimeExponent p) ^ 2 := by ring
  let F : ℝ → WholeLineRealL2 :=
    weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
      p eta c u v U V har
  obtain ⟨H, hH, hFdata, _hFholder, hFcont, hFrep⟩ :=
    exists_weightedGeneratorForcingNaturalPositiveWindowL2Trajectory_chi_zero_data
      p hchi har hM (forcingTimeExponent_pos p) huC hUC huM hUM
        hclose hclose_le hWdiff hWdiff_le
  let Cf : ℝ := reactionLip p.α M ^ 2 * EW ^ 2
  have hCf : 0 ≤ Cf := by
    dsimp only [Cf]
    positivity
  obtain ⟨_alpha, _Hraw, _Draw, _halpha, _halpha1, _hHraw, _hDraw,
      _hrawCont, _hrawHolder, _hrawBound, _hrawJoint, hfJoint, hfactor⟩ :=
    exists_canonicalGeneratorForcingRaw_positive_window_natural_data
      p hM hT ha0 har hrT u₀ hsmall hstrip hTW hbound hreg hMChi
        hFD hfluxd
  let f : ℝ → ℝ → ℝ :=
    weightedGeneratorForcingPositiveWindowClamped
      p eta c hM hT Traj U V har
  have hf_sq : ∀ q ∈ Set.Icc a r,
      Integrable (fun x : ℝ => f q x ^ 2) := by
    intro q hq
    refine (hFdata q hq).1.congr (Eventually.of_forall fun x => ?_)
    simpa only [f, Traj, u, v] using
      congrArg (fun z : ℝ => z ^ 2) (hfactor q hq x).symm
  have hf_le : ∀ q ∈ Set.Icc a r,
      (∫ x : ℝ, f q x ^ 2) ≤ Cf := by
    intro q hq
    rw [show (∫ x : ℝ, f q x ^ 2) =
        ∫ x : ℝ, weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) U V q x ^ 2 by
      apply integral_congr_ae
      filter_upwards with x
      simpa only [f, Traj, u, v] using
        congrArg (fun z : ℝ => z ^ 2) (hfactor q hq x)]
    exact (hFdata q hq).2
  have hFrepClamped : ∀ q ∈ Set.Icc a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q) := by
    intro q hq
    filter_upwards [hFrep q hq] with x hx
    rw [hx]
    simpa only [f, Traj, u, v] using (hfactor q hq x).symm
  have hscalarRestart : ∀ q ∈ Set.Ioc a r, ∀ x,
      weightedPopulation eta (coMovingPath c u) U q x =
        weightedMovingHeatEta eta c (q - a)
            (weightedPopulation eta (coMovingPath c u) U a) x +
          weightedMovingHeatValueHistory eta c a q f x := by
    intro q hq x
    have hrawRestart :=
      wholeLineCauchyBUCMildFixedPoint_weighted_generator_restart
        (eta := eta) p hM hT ha0 hq.1 (hq.2.trans_lt hrT) u₀ hsmall
          (theta := (1 / 2 : ℝ)) (zeta := (1 / 4 : ℝ))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hstrip hTW hbound hreg hD
          (show 0 ≤ E from le_trans (abs_nonneg (deriv (deriv U) 0))
            (hUdd 0)) hUd hUdd hUddcont x
    change weightedPopulation eta (coMovingPath c u) U q x = _
    rw [show weightedPopulation eta (coMovingPath c u) U q x =
        weightedMovingHeatEta eta c (q - a)
            (weightedPopulation eta (coMovingPath c u) U a) x +
          ∫ s in a..q, weightedMovingHeatEta eta c (q - s)
            (weightedGeneratorForcing p eta
              (coMovingPath c u) (coMovingPath c v) U V s) x by
      simpa only [u, v, Traj] using hrawRestart]
    congr 1
    unfold weightedMovingHeatValueHistory
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume a, Measure.ae_ne volume q]
      with s hsa hsq hs
    rw [Set.uIoc_of_le hq.1.le] at hs
    have hsIcc : s ∈ Set.Icc a r :=
      ⟨hs.1.le, hs.2.trans hq.2⟩
    rw [show f s = weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V s by
      funext y
      simpa only [f, Traj, u, v] using hfactor s hsIcc y]
  have hactual : ∀ q ∈ Set.Icc a r,
      wholeLineRealL2Total
          (weightedPopulation eta (coMovingPath c u) U q) =
        weightedMovingHeatFullGeneratorCandidate eta c a
          (wholeLineRealL2Total
            (weightedPopulation eta (coMovingPath c u) U a)) F q :=
    weightedMovingHeatFullGeneratorCandidate_eq_on_window_of_pointwise_restart_bounded_measurable
      (eta := eta) (c := c) (a := a) (r := r) (Cf := Cf) (F := F)
        hCf hWjoint hfJoint hWsq hf_sq hf_le hFrepClamped
        hFcont.aestronglyMeasurable
        (fun q hq => Eventually.of_forall (hscalarRestart q hq))
  exact
    wholeLineCauchyBUCMildFixedPoint_weightedEnergy_data_chi_zero_sharp_of_realized_window
      p hchi hM hT ha0 hat htr hrT (forcingTimeExponent_pos p)
        u₀ hsmall hstrip hTW hreg hUM hXcont hclose hclose_le hWdiff
        hWdiff_le hactual
        (fun q hq => hWx2 q ⟨hq.1.le, hq.2.le⟩)
        (fun q hq => hXrep q ⟨hq.1.le, hq.2.le⟩)
