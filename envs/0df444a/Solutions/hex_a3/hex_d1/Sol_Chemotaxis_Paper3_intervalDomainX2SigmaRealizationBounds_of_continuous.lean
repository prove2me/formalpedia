-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainX2SigmaRealizationBounds_of_continuous
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:29:53.613749+00:00
-- url     : https://prove2.me/submissions/aa884488-3e3d-4645-affa-52f17fe8917d

import Definitions.hex_a8.hex_53.Def_Chemotaxis_PDE_Interval_IntervalDomainContinuousExtension
import Definitions.hex_f8.hex_cd.Def_Chemotaxis_Paper2_IntervalMildPicardRegularity
import Definitions.hex_34.hex_9c.Def_Chemotaxis_Paper3_IntervalDomainStrongEmbedding
import Definitions.hex_71.hex_30.Def_Chemotaxis_Paper3_IntervalDomainStrongRealizationConstruction
import Mathlib

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.PDE.FractionalPower
open Chemotaxis.Paper3
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem reciprocalFractionalPowerWeight_nonneg (L sigma : ℝ) (n : ℕ) :
    0 ≤ reciprocalFractionalPowerWeight L sigma n := by
  dsimp [reciprocalFractionalPowerWeight]
  exact inv_nonneg.mpr (fractionalPowerWeight_pos L sigma n).le
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem derivativeReciprocalFractionalPowerWeight_nonneg
    (L sigma : ℝ) (n : ℕ) :
    0 ≤ derivativeReciprocalFractionalPowerWeight L sigma n := by
  exact mul_nonneg (neumannEigenvalue_nonneg L n)
    (reciprocalFractionalPowerWeight_nonneg L sigma n)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem reciprocalFractionalPowerWeight_succ_le_pseries_majorant
    {L sigma : ℝ} (hL : 0 < L) (hsigma : 1 / 4 < sigma) (n : ℕ) :
    reciprocalFractionalPowerWeight L sigma (n + 1) ≤
      ((Real.pi / L) ^ 2) ^ (-(2 * sigma)) *
        (1 / |(n : ℝ) + 1| ^ (4 * sigma)) := by
  let c : ℝ := (Real.pi / L) ^ 2
  let m : ℕ := n + 1
  have hc_pos : 0 < c := by
    dsimp [c]
    exact sq_pos_of_pos (div_pos Real.pi_pos hL)
  have hm_pos_nat : 0 < m := Nat.succ_pos n
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm_pos_nat
  have hm_sq_pos : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
  have hcm_sq_pos : 0 < c * (m : ℝ) ^ 2 := mul_pos hc_pos hm_sq_pos
  have hneumann :
      neumannEigenvalue L m = c * (m : ℝ) ^ 2 := by
    dsimp [neumannEigenvalue, c]
    ring
  have hbase_le :
      c * (m : ℝ) ^ 2 ≤ 1 + neumannEigenvalue L m := by
    rw [hneumann]
    linarith
  have hexp_nonpos : -(2 * sigma) ≤ 0 := by nlinarith [hsigma]
  have hone_nonneg : 0 ≤ 1 + neumannEigenvalue L m :=
    (one_add_neumannEigenvalue_pos L m).le
  have hrecip_eq :
      reciprocalFractionalPowerWeight L sigma m =
        (1 + neumannEigenvalue L m) ^ (-(2 * sigma)) := by
    dsimp [reciprocalFractionalPowerWeight, fractionalPowerWeight]
    rw [Real.rpow_neg hone_nonneg (2 * sigma)]
  have hpow_le :
      (1 + neumannEigenvalue L m) ^ (-(2 * sigma)) ≤
        (c * (m : ℝ) ^ 2) ^ (-(2 * sigma)) :=
    Real.rpow_le_rpow_of_nonpos hcm_sq_pos hbase_le hexp_nonpos
  have hsquare_rpow :
      ((m : ℝ) ^ 2) ^ (-(2 * sigma)) =
        (m : ℝ) ^ (-(4 * sigma)) := by
    have hpow :
        ((m : ℝ) ^ 2) ^ (-(2 * sigma)) =
          (m : ℝ) ^ ((2 : ℝ) * (-(2 * sigma))) := by
      rw [← Real.rpow_natCast (m : ℝ) 2]
      exact (Real.rpow_mul hm_pos.le (2 : ℝ) (-(2 * sigma))).symm
    calc
      ((m : ℝ) ^ 2) ^ (-(2 * sigma))
          = (m : ℝ) ^ ((2 : ℝ) * (-(2 * sigma))) := hpow
      _ = (m : ℝ) ^ (-(4 * sigma)) := by ring_nf
  have habs :
      |(n : ℝ) + 1| = (m : ℝ) := by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    rw [abs_of_pos hpos]
    dsimp [m]
    norm_num
  have hm_rpow_neg :
      (m : ℝ) ^ (-(4 * sigma)) =
        1 / |(n : ℝ) + 1| ^ (4 * sigma) := by
    rw [habs, Real.rpow_neg hm_pos.le (4 * sigma)]
    ring
  calc
    reciprocalFractionalPowerWeight L sigma (n + 1)
        = reciprocalFractionalPowerWeight L sigma m := by rfl
    _ = (1 + neumannEigenvalue L m) ^ (-(2 * sigma)) := hrecip_eq
    _ ≤ (c * (m : ℝ) ^ 2) ^ (-(2 * sigma)) := hpow_le
    _ = c ^ (-(2 * sigma)) * ((m : ℝ) ^ 2) ^ (-(2 * sigma)) := by
          rw [Real.mul_rpow hc_pos.le (sq_nonneg (m : ℝ))]
    _ = c ^ (-(2 * sigma)) * (1 / |(n : ℝ) + 1| ^ (4 * sigma)) := by
          rw [hsquare_rpow, hm_rpow_neg]
    _ = ((Real.pi / L) ^ 2) ^ (-(2 * sigma)) *
          (1 / |(n : ℝ) + 1| ^ (4 * sigma)) := by
          rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- For `σ > 1/4`, the shifted reciprocal trace associated to
`λₙ = (nπ/L)^2` is summable. -/
theorem reciprocalFractionalPowerWeight_summable_of_sigma_gt_quarter
    {L sigma : ℝ} (hL : 0 < L) (hsigma : 1 / 4 < sigma) :
    Summable fun n : ℕ => reciprocalFractionalPowerWeight L sigma n := by
  have hp : 1 < 4 * sigma := by nlinarith [hsigma]
  have hpseries :
      Summable fun n : ℕ => 1 / |(n : ℝ) + 1| ^ (4 * sigma) :=
    (Real.summable_one_div_nat_add_rpow 1 (4 * sigma)).mpr hp
  have hmajorant :
      Summable fun n : ℕ =>
        ((Real.pi / L) ^ 2) ^ (-(2 * sigma)) *
          (1 / |(n : ℝ) + 1| ^ (4 * sigma)) :=
    hpseries.mul_left (((Real.pi / L) ^ 2) ^ (-(2 * sigma)))
  have htail :
      Summable fun n : ℕ => reciprocalFractionalPowerWeight L sigma (n + 1) := by
    refine Summable.of_nonneg_of_le
      (fun n => reciprocalFractionalPowerWeight_nonneg L sigma (n + 1))
      (fun n =>
        reciprocalFractionalPowerWeight_succ_le_pseries_majorant
          (L := L) (sigma := sigma) hL hsigma n)
      hmajorant
  exact (summable_nat_add_iff (f := fun n : ℕ =>
    reciprocalFractionalPowerWeight L sigma n) 1).mp htail
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem derivativeReciprocalFractionalPowerWeight_succ_le_pseries_majorant
    {L sigma : ℝ} (hL : 0 < L) (hsigma : 3 / 4 < sigma) (n : ℕ) :
    derivativeReciprocalFractionalPowerWeight L sigma (n + 1) ≤
      ((Real.pi / L) ^ 2) ^ (1 - 2 * sigma) *
        (1 / |(n : ℝ) + 1| ^ (4 * sigma - 2)) := by
  let c : ℝ := (Real.pi / L) ^ 2
  let m : ℕ := n + 1
  have hsigma_quarter : 1 / 4 < sigma := by linarith
  have hc_pos : 0 < c := by
    dsimp [c]
    exact sq_pos_of_pos (div_pos Real.pi_pos hL)
  have hm_pos_nat : 0 < m := Nat.succ_pos n
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm_pos_nat
  have hneumann :
      neumannEigenvalue L m = c * (m : ℝ) ^ 2 := by
    dsimp [neumannEigenvalue, c]
    ring
  have hrecip_le :=
    reciprocalFractionalPowerWeight_succ_le_pseries_majorant
      (L := L) (sigma := sigma) hL hsigma_quarter n
  have habs : |(n : ℝ) + 1| = (m : ℝ) := by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    rw [abs_of_pos hpos]
    dsimp [m]
    norm_num
  calc
    derivativeReciprocalFractionalPowerWeight L sigma (n + 1)
        = (c * (m : ℝ) ^ 2) *
            reciprocalFractionalPowerWeight L sigma (n + 1) := by
          dsimp [derivativeReciprocalFractionalPowerWeight]
          rw [show n + 1 = m from rfl, hneumann]
    _ ≤ (c * (m : ℝ) ^ 2) *
          (c ^ (-(2 * sigma)) *
            (1 / |(n : ℝ) + 1| ^ (4 * sigma))) := by
          exact mul_le_mul_of_nonneg_left hrecip_le
            (mul_nonneg hc_pos.le (sq_nonneg (m : ℝ)))
    _ = c ^ (1 - 2 * sigma) *
          (1 / |(n : ℝ) + 1| ^ (4 * sigma - 2)) := by
          rw [habs]
          have hc_id :
              c * c ^ (-(2 * sigma)) = c ^ (1 - 2 * sigma) := by
            calc
              c * c ^ (-(2 * sigma))
                  = c ^ (1 : ℝ) * c ^ (-(2 * sigma)) := by
                    rw [Real.rpow_one]
              _ = c ^ ((1 : ℝ) + (-(2 * sigma))) := by
                    rw [← Real.rpow_add hc_pos 1 (-(2 * sigma))]
              _ = c ^ (1 - 2 * sigma) := by ring_nf
          have hm_id :
              (m : ℝ) ^ 2 * (1 / (m : ℝ) ^ (4 * sigma)) =
                1 / (m : ℝ) ^ (4 * sigma - 2) := by
            calc
              (m : ℝ) ^ 2 * (1 / (m : ℝ) ^ (4 * sigma))
                  = (m : ℝ) ^ (2 : ℝ) /
                      (m : ℝ) ^ (4 * sigma) := by
                    rw [Real.rpow_two]
                    ring
              _ = (m : ℝ) ^ ((2 : ℝ) - 4 * sigma) := by
                    rw [← Real.rpow_sub' hm_pos.le
                      (by ring_nf; linarith [hsigma])]
              _ = 1 / (m : ℝ) ^ (4 * sigma - 2) := by
                    have hexp :
                        (2 : ℝ) - 4 * sigma = -(4 * sigma - 2) := by
                      ring
                    rw [hexp, Real.rpow_neg hm_pos.le (4 * sigma - 2)]
                    rw [one_div]
          calc
            (c * (m : ℝ) ^ 2) *
                (c ^ (-(2 * sigma)) *
                  (1 / (m : ℝ) ^ (4 * sigma)))
                = (c * c ^ (-(2 * sigma))) *
                    ((m : ℝ) ^ 2 *
                      (1 / (m : ℝ) ^ (4 * sigma))) := by
                  ring
            _ = c ^ (1 - 2 * sigma) *
                (1 / (m : ℝ) ^ (4 * sigma - 2)) := by
                  rw [hc_id, hm_id]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- For `σ > 3/4`, the one-derivative reciprocal shifted spectral trace is
summable.  This is the coefficient-side core of the one-dimensional
`X^σ ↪ C¹` embedding. -/
theorem derivativeReciprocalFractionalPowerWeight_summable_of_sigma_gt_three_quarters
    {L sigma : ℝ} (hL : 0 < L) (hsigma : 3 / 4 < sigma) :
    Summable fun n : ℕ =>
      derivativeReciprocalFractionalPowerWeight L sigma n := by
  have hp : 1 < 4 * sigma - 2 := by nlinarith [hsigma]
  have hpseries :
      Summable fun n : ℕ => 1 / |(n : ℝ) + 1| ^ (4 * sigma - 2) :=
    (Real.summable_one_div_nat_add_rpow 1 (4 * sigma - 2)).mpr hp
  have hmajorant :
      Summable fun n : ℕ =>
        ((Real.pi / L) ^ 2) ^ (1 - 2 * sigma) *
          (1 / |(n : ℝ) + 1| ^ (4 * sigma - 2)) :=
    hpseries.mul_left (((Real.pi / L) ^ 2) ^ (1 - 2 * sigma))
  have htail :
      Summable fun n : ℕ =>
        derivativeReciprocalFractionalPowerWeight L sigma (n + 1) := by
    refine Summable.of_nonneg_of_le
      (fun n => derivativeReciprocalFractionalPowerWeight_nonneg L sigma (n + 1))
      (fun n =>
        derivativeReciprocalFractionalPowerWeight_succ_le_pseries_majorant
          (L := L) (sigma := sigma) hL hsigma n)
      hmajorant
  exact (summable_nat_add_iff (f := fun n : ℕ =>
    derivativeReciprocalFractionalPowerWeight L sigma n) 1).mp htail
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Weighted `ℓ²` coefficients are `ℓ¹` once the reciprocal spectral trace is
summable.  This is the Cauchy-Schwarz/Young inequality core of the
one-dimensional fractional-domain embedding. -/
theorem coeff_norm_summable_of_reciprocal_trace
    {L sigma : ℝ} (a : ℕ → ℂ)
    (henergy : Summable fun n : ℕ => fractionalPowerEnergyTerm L sigma a n)
    (htrace : Summable fun n : ℕ => reciprocalFractionalPowerWeight L sigma n) :
    Summable fun n : ℕ => ‖a n‖ := by
  let majorant : ℕ → ℝ := fun n =>
    (1 / 2 : ℝ) *
      (fractionalPowerEnergyTerm L sigma a n +
        reciprocalFractionalPowerWeight L sigma n)
  have hmajorant :
      Summable majorant := by
    dsimp [majorant]
    exact (henergy.add htrace).mul_left (1 / 2 : ℝ)
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg (a n)) ?_ hmajorant
  intro n
  have hwpos := fractionalPowerWeight_pos L sigma n
  have hyoung :
      2 * ‖a n‖ * (1 : ℝ) ≤
        fractionalPowerWeight L sigma n * ‖a n‖ ^ 2 +
          (fractionalPowerWeight L sigma n)⁻¹ * (1 : ℝ) ^ 2 :=
    two_mul_le_add_mul_sq (a := ‖a n‖) (b := (1 : ℝ)) hwpos
  dsimp [majorant, fractionalPowerEnergyTerm, reciprocalFractionalPowerWeight]
  nlinarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem sqrt_fractionalPowerEnergy_mul_sqrt_reciprocal_eq_norm
    (L sigma : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    Real.sqrt (fractionalPowerEnergyTerm L sigma a n) *
        Real.sqrt (reciprocalFractionalPowerWeight L sigma n) = ‖a n‖ := by
  have hwpos : 0 < fractionalPowerWeight L sigma n :=
    fractionalPowerWeight_pos L sigma n
  have henergy_nonneg :
      0 ≤ fractionalPowerEnergyTerm L sigma a n :=
    fractionalPowerEnergyTerm_nonneg L sigma a n
  rw [← Real.sqrt_mul henergy_nonneg]
  have hprod :
      fractionalPowerEnergyTerm L sigma a n *
          reciprocalFractionalPowerWeight L sigma n = ‖a n‖ ^ 2 := by
    dsimp [fractionalPowerEnergyTerm, reciprocalFractionalPowerWeight]
    field_simp [hwpos.ne']
  rw [hprod, Real.sqrt_sq (norm_nonneg (a n))]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- Quantitative Cauchy-Schwarz form of the one-dimensional spectral
embedding: weighted `ℓ²` coefficients and the reciprocal trace control the
plain `ℓ¹` coefficient norm. -/
theorem tsum_coeff_norm_le_fractionalPowerEnergy_mul_trace
    {L sigma : ℝ} (a : ℕ → ℂ)
    (henergy : Summable fun n : ℕ => fractionalPowerEnergyTerm L sigma a n)
    (htrace : Summable fun n : ℕ => reciprocalFractionalPowerWeight L sigma n) :
    (∑' n : ℕ, ‖a n‖) ≤
      (∑' n : ℕ, fractionalPowerEnergyTerm L sigma a n) ^ (1 / (2 : ℝ)) *
        (∑' n : ℕ, reciprocalFractionalPowerWeight L sigma n) ^ (1 / (2 : ℝ)) := by
  let f : ℕ → ℝ := fun n =>
    Real.sqrt (fractionalPowerEnergyTerm L sigma a n)
  let g : ℕ → ℝ := fun n =>
    Real.sqrt (reciprocalFractionalPowerWeight L sigma n)
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n => Real.sqrt_nonneg _
  have hg_nonneg : ∀ n, 0 ≤ g n := fun n => Real.sqrt_nonneg _
  have hf_sum : Summable fun n : ℕ => f n ^ (2 : ℝ) := by
    dsimp [f]
    convert henergy using 1
    ext n
    rw [Real.rpow_two,
      Real.sq_sqrt (fractionalPowerEnergyTerm_nonneg L sigma a n)]
  have hg_sum : Summable fun n : ℕ => g n ^ (2 : ℝ) := by
    dsimp [g]
    convert htrace using 1
    ext n
    rw [Real.rpow_two,
      Real.sq_sqrt (reciprocalFractionalPowerWeight_nonneg L sigma n)]
  have hholder := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg
    (p := (2 : ℝ)) (q := (2 : ℝ))
    Real.HolderConjugate.two_two hf_nonneg hg_nonneg hf_sum hg_sum
  dsimp [f, g] at hholder
  simpa [sqrt_fractionalPowerEnergy_mul_sqrt_reciprocal_eq_norm,
    Real.rpow_two, Real.sq_sqrt, fractionalPowerEnergyTerm_nonneg,
    reciprocalFractionalPowerWeight_nonneg] using hholder
end Chemotaxis.PDE.FractionalPower
end
end

section
open Chemotaxis.Paper2 Chemotaxis.IntervalDomain Chemotaxis.PDE MeasureTheory Filter
open Chemotaxis.IntervalDomainExistence
open scoped Topology
namespace Chemotaxis
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Zero endpoint derivative of any lift at `x = 0`.**  For every
`g : intervalDomainPoint → ℝ`, the zero-extension `intervalDomainLift g` has
`deriv … 0 = 0`: if it is differentiable at `0` the constant-`0` left side pins
the derivative to `0`; otherwise `deriv` is `0` by convention. -/
theorem intervalDomainLift_deriv_at_zero_eq_zero (g : intervalDomainPoint → ℝ) :
    deriv (intervalDomainLift g) 0 = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (intervalDomainLift g) 0
  · have hHas := hdiff.hasDerivAt
    have hEqOn : ∀ z ∈ Set.Iio (0 : ℝ), intervalDomainLift g z = 0 := by
      intro z hz
      have hzn : z ∉ Set.Icc (0 : ℝ) 1 := fun h => absurd h.1 (not_le.mpr hz)
      simp [intervalDomainLift, hzn]
    have hval : intervalDomainLift g 0 = 0 := by
      have h1 := (hdiff.continuousAt.continuousWithinAt (s := Set.Iio (0 : ℝ))).tendsto
      have h2 : Filter.Tendsto (intervalDomainLift g)
          (nhdsWithin 0 (Set.Iio 0)) (𝓝 0) := by
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin] with z hz using (hEqOn z hz).symm
      exact tendsto_nhds_unique h1 h2
    have hc : HasDerivWithinAt (intervalDomainLift g) 0 (Set.Iio 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iio (0 : ℝ)) (0 : ℝ)).congr hEqOn hval
    have huniq := uniqueDiffWithinAt_Iio (0 : ℝ)
    have e1 := hHas.hasDerivWithinAt.derivWithin huniq
    have e2 := hc.derivWithin huniq
    exact e1.symm.trans e2
  · exact deriv_zero_of_not_differentiableAt hdiff
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
/-- **Zero endpoint derivative of any lift at `x = 1`** (right-endpoint mirror of
`intervalDomainLift_deriv_at_zero_eq_zero`). -/
theorem intervalDomainLift_deriv_at_one_eq_zero (g : intervalDomainPoint → ℝ) :
    deriv (intervalDomainLift g) 1 = 0 := by
  by_cases hdiff : DifferentiableAt ℝ (intervalDomainLift g) 1
  · have hHas := hdiff.hasDerivAt
    have hEqOn : ∀ z ∈ Set.Ioi (1 : ℝ), intervalDomainLift g z = 0 := by
      intro z hz
      have hzn : z ∉ Set.Icc (0 : ℝ) 1 := fun h => absurd h.2 (not_le.mpr hz)
      simp [intervalDomainLift, hzn]
    have hval : intervalDomainLift g 1 = 0 := by
      have h1 := (hdiff.continuousAt.continuousWithinAt (s := Set.Ioi (1 : ℝ))).tendsto
      have h2 : Filter.Tendsto (intervalDomainLift g)
          (nhdsWithin 1 (Set.Ioi 1)) (𝓝 0) := by
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin] with z hz using (hEqOn z hz).symm
      exact tendsto_nhds_unique h1 h2
    have hc : HasDerivWithinAt (intervalDomainLift g) 0 (Set.Ioi 1) 1 :=
      (hasDerivWithinAt_const (1 : ℝ) (Set.Ioi (1 : ℝ)) (0 : ℝ)).congr hEqOn hval
    have huniq := uniqueDiffWithinAt_Ioi (1 : ℝ)
    have e1 := hHas.hasDerivWithinAt.derivWithin huniq
    have e2 := hc.derivWithin huniq
    exact e1.symm.trans e2
  · exact deriv_zero_of_not_differentiableAt hdiff
end Chemotaxis
end

section
namespace Chemotaxis.Paper3
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Weighted energy times the derivative reciprocal trace recovers the
frequency-weighted coefficient norm. -/
theorem sqrt_energy_mul_sqrt_derivativeReciprocal_eq
    (sigma : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    Real.sqrt (fractionalPowerEnergyTerm 1 sigma a n) *
        Real.sqrt (derivativeReciprocalFractionalPowerWeight 1 sigma n) =
      Real.sqrt (neumannEigenvalue 1 n) * ‖a n‖ := by
  have hwpos := fractionalPowerWeight_pos 1 sigma n
  have hlambda := neumannEigenvalue_nonneg 1 n
  have henergy := fractionalPowerEnergyTerm_nonneg 1 sigma a n
  rw [← Real.sqrt_mul henergy]
  have hprod :
      fractionalPowerEnergyTerm 1 sigma a n *
          derivativeReciprocalFractionalPowerWeight 1 sigma n =
        neumannEigenvalue 1 n * ‖a n‖ ^ 2 := by
    dsimp [fractionalPowerEnergyTerm,
      derivativeReciprocalFractionalPowerWeight,
      reciprocalFractionalPowerWeight]
    field_simp [hwpos.ne']
  rw [hprod, Real.sqrt_mul hlambda, Real.sqrt_sq (norm_nonneg (a n))]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The differentiated coefficient amplitudes are summable whenever both the
fractional energy and the derivative trace are summable. -/
theorem sqrt_eigen_mul_coeff_norm_summable
    {sigma : ℝ} (a : ℕ → ℂ)
    (henergy : Summable fun n : ℕ => fractionalPowerEnergyTerm 1 sigma a n)
    (htrace : Summable fun n : ℕ =>
      derivativeReciprocalFractionalPowerWeight 1 sigma n) :
    Summable fun n : ℕ => Real.sqrt (neumannEigenvalue 1 n) * ‖a n‖ := by
  let majorant : ℕ → ℝ := fun n =>
    (1 / 2 : ℝ) *
      (fractionalPowerEnergyTerm 1 sigma a n +
        derivativeReciprocalFractionalPowerWeight 1 sigma n)
  have hmajorant : Summable majorant :=
    (henergy.add htrace).mul_left (1 / 2 : ℝ)
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_ hmajorant
  intro n
  have hyoung := two_mul_le_add_sq
    (Real.sqrt (fractionalPowerEnergyTerm 1 sigma a n))
    (Real.sqrt (derivativeReciprocalFractionalPowerWeight 1 sigma n))
  have hleft := sqrt_energy_mul_sqrt_derivativeReciprocal_eq sigma a n
  have he := Real.sq_sqrt (fractionalPowerEnergyTerm_nonneg 1 sigma a n)
  have ht := Real.sq_sqrt
    (derivativeReciprocalFractionalPowerWeight_nonneg 1 sigma n)
  dsimp [majorant]
  have htwo : 2 *
      (Real.sqrt (fractionalPowerEnergyTerm 1 sigma a n) *
        Real.sqrt (derivativeReciprocalFractionalPowerWeight 1 sigma n)) ≤
      Real.sqrt (fractionalPowerEnergyTerm 1 sigma a n) ^ 2 +
        Real.sqrt (derivativeReciprocalFractionalPowerWeight 1 sigma n) ^ 2 := by
    nlinarith [hyoung]
  rw [hleft] at htwo
  nlinarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Quantitative derivative-trace Cauchy-Schwarz estimate. -/
theorem tsum_sqrt_eigen_mul_coeff_norm_le
    {sigma : ℝ} (a : ℕ → ℂ)
    (henergy : Summable fun n : ℕ => fractionalPowerEnergyTerm 1 sigma a n)
    (htrace : Summable fun n : ℕ =>
      derivativeReciprocalFractionalPowerWeight 1 sigma n) :
    (∑' n : ℕ, Real.sqrt (neumannEigenvalue 1 n) * ‖a n‖) ≤
      Real.sqrt (∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma a n) *
        Real.sqrt
          (∑' n : ℕ,
            derivativeReciprocalFractionalPowerWeight 1 sigma n) := by
  let f : ℕ → ℝ := fun n =>
    Real.sqrt (fractionalPowerEnergyTerm 1 sigma a n)
  let g : ℕ → ℝ := fun n =>
    Real.sqrt (derivativeReciprocalFractionalPowerWeight 1 sigma n)
  have hf : Summable fun n : ℕ => f n ^ (2 : ℝ) := by
    dsimp [f]
    convert henergy using 1
    ext n
    rw [Real.rpow_two,
      Real.sq_sqrt (fractionalPowerEnergyTerm_nonneg 1 sigma a n)]
  have hg : Summable fun n : ℕ => g n ^ (2 : ℝ) := by
    dsimp [g]
    convert htrace using 1
    ext n
    rw [Real.rpow_two,
      Real.sq_sqrt
        (derivativeReciprocalFractionalPowerWeight_nonneg 1 sigma n)]
  have hholder := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg
    (p := (2 : ℝ)) (q := (2 : ℝ))
    Real.HolderConjugate.two_two
    (fun n => Real.sqrt_nonneg _) (fun n => Real.sqrt_nonneg _) hf hg
  have hleftEq : (∑' n : ℕ, f n * g n) =
      ∑' n : ℕ, Real.sqrt (neumannEigenvalue 1 n) * ‖a n‖ := by
    apply tsum_congr
    intro n
    exact sqrt_energy_mul_sqrt_derivativeReciprocal_eq sigma a n
  have hfEq : (∑' n : ℕ, f n ^ (2 : ℝ)) =
      ∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma a n := by
    apply tsum_congr
    intro n
    dsimp [f]
    rw [Real.rpow_two,
      Real.sq_sqrt (fractionalPowerEnergyTerm_nonneg 1 sigma a n)]
  have hgEq : (∑' n : ℕ, g n ^ (2 : ℝ)) =
      ∑' n : ℕ, derivativeReciprocalFractionalPowerWeight 1 sigma n := by
    apply tsum_congr
    intro n
    dsimp [g]
    rw [Real.rpow_two,
      Real.sq_sqrt
        (derivativeReciprocalFractionalPowerWeight_nonneg 1 sigma n)]
  rw [hleftEq, hfEq, hgEq] at hholder
  simpa [Real.sqrt_eq_rpow] using hholder
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.PDE
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.IntervalCosineInversion
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalMildPicardRegularity
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Absolute summability of the normalized interval cosine coefficients
implies absolute summability of the Fourier coefficients of the even doubled
reflection. -/
theorem fourierCoeff_reflCircle_summable_of_cosineCoeffs_abs
    (f : ℝ → ℝ) (hf : Continuous f)
    (hcos : Summable fun n : ℕ => |cosineCoeffs f n|) :
    Summable fun n : ℤ => fourierCoeff (reflCircle f) n := by
  have hnat : Summable fun n : ℕ => fourierCoeff (reflCircle f) (n : ℤ) := by
    apply Summable.of_norm_bounded hcos
    intro n
    have hreal := fourierCoeff_ofReal_re f hf (n : ℤ)
    have hcoeff := cosineCoeffs_eq f hf n
    rw [← hreal, Complex.norm_real, Real.norm_eq_abs]
    rw [← fourierCoeff_reflCircle] at hcoeff
    by_cases hn : n = 0
    · subst n
      have habs := congrArg abs hcoeff.symm
      simpa using le_of_eq habs
    · simp only [if_neg hn] at hcoeff
      rw [hcoeff]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [abs_nonneg (fourierCoeff (reflCircle f) (n : ℤ)).re]
  apply Summable.of_nat_of_neg hnat
  simpa only [fourierCoeff_reflCircle,
    fco_neg f hf] using hnat
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3ClampPoint_continuous : Continuous paper3ClampPoint := by
  exact Continuous.subtype_mk
    (continuous_const.max (continuous_id.min continuous_const)) _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3ClampPoint_eq_self {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (paper3ClampPoint x).1 = x := by
  simp only [paper3ClampPoint]
  rw [min_eq_left hx.2, max_eq_right hx.1]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3ClampedPerturbationProfile_continuous
    {uStar : ℝ} {w : intervalDomainPoint → ℝ} (hw : Continuous w) :
    Continuous (paper3ClampedPerturbationProfile uStar w) := by
  exact (hw.comp paper3ClampPoint_continuous).sub continuous_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3ClampedPerturbationProfile_eq_lift
    (uStar : ℝ) (w : intervalDomainPoint → ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    paper3ClampedPerturbationProfile uStar w x =
      intervalDomainLift w x - uStar := by
  unfold paper3ClampedPerturbationProfile
  rw [intervalDomainLift, dif_pos hx]
  congr 2
  exact Subtype.ext (paper3ClampPoint_eq_self hx)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3ClampedPerturbationProfile_cosineCoeffs
    (uStar : ℝ) (w : intervalDomainPoint → ℝ) (n : ℕ) :
    cosineCoeffs (paper3ClampedPerturbationProfile uStar w) n =
      cosineCoeffs (fun x => intervalDomainLift w x - uStar) n := by
  simp only [cosineCoeffs_eq_factor_mul_integral]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := by
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  change Real.cos ((n : ℝ) * Real.pi * x) *
      paper3ClampedPerturbationProfile uStar w x =
    Real.cos ((n : ℝ) * Real.pi * x) *
      (intervalDomainLift w x - uStar)
  rw [paper3ClampedPerturbationProfile_eq_lift uStar w hxIcc]
end
end Chemotaxis.Paper3
end

open Chemotaxis.PDE
open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.IntervalCosineInversion
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalMildPicardRegularity
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {sigma uStar : ℝ} {w : intervalDomainPoint → ℝ}
    (hsigma : 3 / 4 < sigma) (hw : Continuous w)
    (hmem : IntervalDomainX2SigmaPerturbation sigma uStar w) :
    IntervalDomainX2SigmaRealizationBounds sigma uStar w := by
  let a : ℕ → ℂ := intervalDomainPerturbationCosineCoeff uStar w
  let f : ℝ → ℝ := paper3ClampedPerturbationProfile uStar w
  let S : ℝ → ℝ := fun x =>
    ∑' n : ℕ, unitIntervalCosineMode n x * cosineCoeffs f n
  have hf : Continuous f := by
    simpa [f] using paper3ClampedPerturbationProfile_continuous hw
  have henergy : Summable fun n : ℕ =>
      fractionalPowerEnergyTerm 1 sigma a n := by
    exact hmem
  have htrace : Summable fun n : ℕ =>
      reciprocalFractionalPowerWeight 1 sigma n :=
    reciprocalFractionalPowerWeight_summable_of_sigma_gt_quarter
      (L := 1) (sigma := sigma) (by norm_num) (by linarith)
  have hdtrace : Summable fun n : ℕ =>
      derivativeReciprocalFractionalPowerWeight 1 sigma n :=
    derivativeReciprocalFractionalPowerWeight_summable_of_sigma_gt_three_quarters
      (L := 1) (sigma := sigma) (by norm_num) hsigma
  have hacoeff : ∀ n : ℕ,
      cosineCoeffs f n = (a n).re := by
    intro n
    rw [paper3ClampedPerturbationProfile_cosineCoeffs]
    simp [a, intervalDomainPerturbationCosineCoeff]
  have hacoeffC : ∀ n : ℕ, (a n : ℂ) = (cosineCoeffs f n : ℝ) := by
    intro n
    simp only [a, intervalDomainPerturbationCosineCoeff]
    rw [← paper3ClampedPerturbationProfile_cosineCoeffs]
  have haNorm : Summable fun n : ℕ => ‖a n‖ :=
    coeff_norm_summable_of_reciprocal_trace a henergy htrace
  have hfAbs : Summable fun n : ℕ => |cosineCoeffs f n| := by
    convert haNorm using 1
    ext n
    rw [hacoeffC n, Complex.norm_real, Real.norm_eq_abs]
  have hfourier : Summable fun n : ℤ => fourierCoeff (reflCircle f) n :=
    fourierCoeff_reflCircle_summable_of_cosineCoeffs_abs f hf hfAbs
  have hScont : Continuous S := by
    unfold S
    exact continuous_tsum
      (fun n => by unfold unitIntervalCosineMode; fun_prop)
      hfAbs
      (fun n x => by
        rw [Real.norm_eq_abs, abs_mul]
        calc
          |unitIntervalCosineMode n x| * |cosineCoeffs f n| ≤
              1 * |cosineCoeffs f n| :=
            mul_le_mul_of_nonneg_right
              (by
                unfold unitIntervalCosineMode
                exact Real.abs_cos_le_one _)
              (abs_nonneg _)
          _ = |cosineCoeffs f n| := one_mul _)
  have hSeq : Set.EqOn S f (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    exact (intervalCosine_hasSum_pointwise f hf hx hfourier).tsum_eq
  have hSeqIcc : Set.EqOn S f (Set.Icc (0 : ℝ) 1) := by
    have hclosure := hSeq.closure hScont hf
    intro x hx
    apply hclosure
    simpa using hx
  have hvalueCauchy :=
    tsum_coeff_norm_le_fractionalPowerEnergy_mul_trace a henergy htrace
  have haDeriv : Summable fun n : ℕ =>
      Real.sqrt (neumannEigenvalue 1 n) * ‖a n‖ :=
    sqrt_eigen_mul_coeff_norm_summable a henergy hdtrace
  have hfreq : ∀ n : ℕ,
      Real.sqrt (neumannEigenvalue 1 n) = (n : ℝ) * Real.pi := by
    intro n
    rw [neumannEigenvalue]
    have hfreq0 : 0 ≤ (n : ℝ) * Real.pi := mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le
    simpa using Real.sqrt_sq hfreq0
  have hfDeriv : Summable fun n : ℕ =>
      |cosineCoeffs f n| * ((n : ℝ) * Real.pi) := by
    convert haDeriv using 1
    ext n
    rw [hfreq n, hacoeffC n, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hderivCauchy :=
    tsum_sqrt_eigen_mul_coeff_norm_le a henergy hdtrace
  refine
    { value_bound := ?_
      gradient_bound := ?_ }
  · intro x
    have hx := x.2
    have hfx : f x.1 = w x - uStar := by
      change paper3ClampedPerturbationProfile uStar w x.1 = w x - uStar
      rw [paper3ClampedPerturbationProfile_eq_lift uStar w hx]
      simp [intervalDomainLift]
    have hsum : Summable fun n : ℕ =>
        unitIntervalCosineMode n x.1 * cosineCoeffs f n := by
      apply Summable.of_norm_bounded hfAbs
      intro n
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (by
          unfold unitIntervalCosineMode
          exact Real.abs_cos_le_one _)
    have hSbound : |S x.1| ≤ ∑' n : ℕ, |cosineCoeffs f n| :=
      hsum.hasSum.norm_le_of_bounded hfAbs.hasSum (fun n => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (by
            unfold unitIntervalCosineMode
            exact Real.abs_cos_le_one _))
    calc
      |w x - uStar| = |S x.1| := by rw [hSeqIcc hx, hfx]
      _ ≤ ∑' n : ℕ, |cosineCoeffs f n| := hSbound
      _ = ∑' n : ℕ, ‖a n‖ := by
        apply tsum_congr
        intro n
        rw [hacoeffC n, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma a n) ^
            (1 / (2 : ℝ)) *
          (∑' n : ℕ, reciprocalFractionalPowerWeight 1 sigma n) ^
            (1 / (2 : ℝ)) := hvalueCauchy
      _ = intervalDomainX2SigmaValueTrace sigma *
          intervalDomainX2SigmaDistance sigma uStar w := by
        simp only [intervalDomainX2SigmaValueTrace,
          intervalDomainX2SigmaDistance, a, Real.sqrt_eq_rpow]
        ring
  · intro x
    change |deriv (intervalDomainLift (fun y => w y - uStar)) x.1| ≤ _
    by_cases hx0 : x.1 = 0
    · rw [hx0, intervalDomainLift_deriv_at_zero_eq_zero]
      have hsimpa := mul_nonneg
              (intervalDomainX2SigmaDerivativeTrace_nonneg sigma)
              (Real.sqrt_nonneg
                (∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma a n));
                simp only [abs_zero, ge_iff_le] at hsimpa ⊢; exact hsimpa
    by_cases hx1 : x.1 = 1
    · rw [hx1, intervalDomainLift_deriv_at_one_eq_zero]
      have hsimpa := mul_nonneg
              (intervalDomainX2SigmaDerivativeTrace_nonneg sigma)
              (Real.sqrt_nonneg
                (∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma a n));
                simp only [abs_zero, ge_iff_le] at hsimpa ⊢; exact hsimpa
    have hxIoo : x.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne x.2.1 (Ne.symm hx0),
        lt_of_le_of_ne x.2.2 hx1⟩
    let dS : ℝ := ∑' n : ℕ,
      cosineCoeffs f n *
        (-((n : ℝ) * Real.pi) *
          Real.sin ((n : ℝ) * Real.pi * x.1))
    have hSd := cosineSeries_hasDerivAt_of_gradSummable hfDeriv x.1
    have hevent : Filter.EventuallyEq (nhds x.1)
        (intervalDomainLift (fun y => w y - uStar))
        (fun z => ∑' k : ℕ,
          cosineCoeffs f k * Real.cos ((k : ℝ) * Real.pi * z)) := by
      refine Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo hxIoo) ?_
      intro y hy
      calc
        intervalDomainLift (fun z => w z - uStar) y = f y := by
          change intervalDomainLift (fun z => w z - uStar) y =
            paper3ClampedPerturbationProfile uStar w y
          simp only [intervalDomainLift, Set.Ioo_subset_Icc_self hy, dif_pos]
          rw [paper3ClampedPerturbationProfile_eq_lift uStar w
            (Set.Ioo_subset_Icc_self hy)]
          simp [intervalDomainLift, Set.Ioo_subset_Icc_self hy]
        _ = S y := (hSeq hy).symm
        _ = ∑' k : ℕ,
            cosineCoeffs f k * Real.cos ((k : ℝ) * Real.pi * y) := by
          simp only [S, unitIntervalCosineMode]
          apply tsum_congr
          intro k
          ring
    have hphysical : HasDerivAt
        (intervalDomainLift (fun y => w y - uStar)) dS x.1 := by
      simpa [S, dS] using hSd.congr_of_eventuallyEq hevent
    have hdSum : Summable fun n : ℕ =>
        cosineCoeffs f n *
          (-((n : ℝ) * Real.pi) *
            Real.sin ((n : ℝ) * Real.pi * x.1)) := by
      apply Summable.of_norm_bounded hfDeriv
      intro n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
      rw [abs_of_nonneg
        (mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le)]
      calc
        |cosineCoeffs f n| *
            (((n : ℝ) * Real.pi) *
              |Real.sin ((n : ℝ) * Real.pi * x.1)|) ≤
          |cosineCoeffs f n| * (((n : ℝ) * Real.pi) * 1) := by
            gcongr
            exact Real.abs_sin_le_one _
        _ = |cosineCoeffs f n| * ((n : ℝ) * Real.pi) := by ring
    have hdBound : |dS| ≤
        ∑' n : ℕ, |cosineCoeffs f n| * ((n : ℝ) * Real.pi) := by
      dsimp [dS]
      exact hdSum.hasSum.norm_le_of_bounded hfDeriv.hasSum (fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
        rw [abs_of_nonneg
          (mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le)]
        calc
          |cosineCoeffs f n| *
              (((n : ℝ) * Real.pi) *
                |Real.sin ((n : ℝ) * Real.pi * x.1)|) ≤
            |cosineCoeffs f n| * (((n : ℝ) * Real.pi) * 1) := by
              gcongr
              exact Real.abs_sin_le_one _
          _ = |cosineCoeffs f n| * ((n : ℝ) * Real.pi) := by ring)
    rw [hphysical.deriv]
    calc
      |dS| ≤ ∑' n : ℕ,
          |cosineCoeffs f n| * ((n : ℝ) * Real.pi) := hdBound
      _ = ∑' n : ℕ, Real.sqrt (neumannEigenvalue 1 n) * ‖a n‖ := by
        apply tsum_congr
        intro n
        rw [hfreq n, hacoeffC n, Complex.norm_real, Real.norm_eq_abs]
        ring
      _ ≤ Real.sqrt (∑' n : ℕ,
            fractionalPowerEnergyTerm 1 sigma a n) *
          Real.sqrt (∑' n : ℕ,
            derivativeReciprocalFractionalPowerWeight 1 sigma n) :=
        hderivCauchy
      _ = intervalDomainX2SigmaDerivativeTrace sigma *
          intervalDomainX2SigmaDistance sigma uStar w := by
        simp only [intervalDomainX2SigmaDerivativeTrace,
          intervalDomainX2SigmaDistance, a]
        ring
