-- Prove2me | solution 1 for CVQKD.Discrete.ambient_bessel
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:27.478572+00:00
-- url     : https://prove2.me/submissions/28fcf04c-3152-465b-abba-42eaacd022ca

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_b2.hex_02.Def_CVQKD_Components_OpticalRegrouping
import Definitions.hex_dd.hex_ba.Def_CVQKD_Components_OpticalTotality
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_85.hex_0a.Def_CVQKD_Resolution_AmplitudeAnalysis
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Theorems.hex_05.hex_d3.Thm_CVQKD_Discrete_coherent_measurable_ae
import Theorems.hex_6f.hex_6d.Thm_CVQKD_Operator_tendsto_normalizedCutoff
import Theorems.hex_1f.hex_79.Thm_CVQKD_Resolution_finiteProjectedResolution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section

section
/-! Full-ball Bessel bound for every ambient vector, via projections
and Fatou. The resolution normalization is the project's manuscriptMeasure. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

private theorem ball_ae (n : ℕ) : ∀ᵐ X ∂manuscriptMeasure n, X ∈ matrixBall :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_matrixBall)

private theorem finite_bessel {n : ℕ} (hn : 4 ≤ n) (K : ℕ) (v : PhysicalSpace n) :
    (∫⁻ X, ENNReal.ofReal (‖inner ℂ v (normalizedCutoff n K X)‖ ^ 2)
      ∂manuscriptMeasure n) ≤ ENNReal.ofReal (‖v‖ ^ 2) := by
  let P := pairCutoff n K
  let w := P.starProjection v
  have hw : w ∈ pairCutoff n K := P.starProjection_apply_mem v
  obtain ⟨hi, he⟩ := finiteProjectedResolution n hn K w w hw hw
  have heq : (fun X => inner ℂ w (normalizedCutoff n K X) * inner ℂ (normalizedCutoff n K X) w) =
      fun X => ((‖inner ℂ v (normalizedCutoff n K X)‖ ^ 2 : ℝ) : ℂ) := by
    funext X
    have hc : inner ℂ w (normalizedCutoff n K X) = inner ℂ v (normalizedCutoff n K X) := by
      rw [show w = P.starProjection v by rfl, P.inner_starProjection_left_eq_right,
        P.starProjection_eq_self_iff.mpr (normalizedCutoff_mem_pairCutoff n K X)]
    rw [← inner_conj_symm (normalizedCutoff n K X) w, hc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [heq] at hi he
  rw [integral_complex_ofReal] at he
  have hh := congrArg Complex.re he
  rw [Complex.ofReal_re] at hh
  have hw' : (inner ℂ w w).re = ‖w‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
  rw [hw'] at hh
  have hr : Integrable (fun X => ‖inner ℂ v (normalizedCutoff n K X)‖ ^ 2)
      (manuscriptMeasure n) := hi.re
  rw [← ofReal_integral_eq_lintegral_ofReal hr (Eventually.of_forall fun _ => sq_nonneg _), hh]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (P.norm_starProjection_apply_le v) 2)
end CVQKD.Discrete
end

/-! Full-ball Bessel bound for every ambient vector, via projections
and Fatou. The resolution normalization is the project's manuscriptMeasure. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete

theorem solution {n : ℕ} (hn : 4 ≤ n) (v : PhysicalSpace n) :
    Integrable (fun X => ‖inner ℂ v (normalizedCoherent n X)‖ ^ 2) (manuscriptMeasure n) ∧
    (∫ X, ‖inner ℂ v (normalizedCoherent n X)‖ ^ 2 ∂manuscriptMeasure n) ≤ ‖v‖ ^ 2 := by
  have hn0 : 0 < n := by omega
  let f (K : ℕ) (X : ParameterMatrix) := ENNReal.ofReal (‖inner ℂ v (normalizedCutoff n K X)‖ ^ 2)
  let g (X : ParameterMatrix) := ‖inner ℂ v (normalizedCoherent n X)‖ ^ 2
  have hf (K : ℕ) : Measurable (f K) := by
    have hc : Continuous (normalizedCutoff n K) := by unfold normalizedCutoff; fun_prop
    exact ((continuous_const.inner hc).norm.pow 2).measurable.ennreal_ofReal
  have hl : (∫⁻ X, ENNReal.ofReal (g X) ∂manuscriptMeasure n) ≤ ENNReal.ofReal (‖v‖ ^ 2) := by
    refine le_trans (le_of_eq ?_) ((lintegral_liminf_le (μ := manuscriptMeasure n) (u := atTop)
      hf).trans (liminf_le_of_frequently_le' (Eventually.frequently
        (Eventually.of_forall (fun K => finite_bessel hn K v)))))
    apply lintegral_congr_ae
    filter_upwards [ball_ae n] with X hX
    have ht : Tendsto (fun K => f K X) atTop (𝓝 (ENNReal.ofReal (g X))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((tendsto_const_nhds.inner (tendsto_normalizedCutoff n hn0 X hX)).norm).pow 2)
    exact ht.liminf_eq.symm
  have hg : AEStronglyMeasurable g (manuscriptMeasure n) :=
    (aestronglyMeasurable_const.inner
      (coherent_measurable_ae hn0 id measurable_id (ball_ae n))).norm.pow 2
  have hnn : 0 ≤ᵐ[manuscriptMeasure n] g := Eventually.of_forall (fun _ => sq_nonneg _)
  have hi : Integrable g (manuscriptMeasure n) :=
    ⟨hg, (hasFiniteIntegral_iff_ofReal hnn).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn] at hl
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hl⟩
