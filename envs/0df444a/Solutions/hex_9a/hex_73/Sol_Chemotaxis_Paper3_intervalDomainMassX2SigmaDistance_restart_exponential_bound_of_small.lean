-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainMassX2SigmaDistance_restart_exponential_bound_of_small
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:54:34.720296+00:00
-- url     : https://prove2.me/submissions/430b4b08-f4ad-4c58-b966-b8af29853635

import Definitions.hex_dd.hex_41.Def_Chemotaxis_PDE_Interval_WeightedCoefficientDuhamel
import Definitions.hex_ba.hex_8b.Def_Chemotaxis_Paper2_IntervalDomainMPhysicalRestart
import Definitions.hex_8c.hex_53.Def_Chemotaxis_Paper3_IntervalDomainMinimalStrongDuhamel
import Definitions.hex_52.hex_05.Def_Chemotaxis_Paper3_IntervalDomainStrongSliceNonlinearEstimate
import Mathlib
import Theorems.hex_a0.hex_6c.Thm_Chemotaxis_Paper3_WeightedQuadraticDuhamelData_exponential_bound
import Theorems.hex_eb.hex_59.Thm_Chemotaxis_Paper3_exists_fullNonlinearRemainderFluxExpansionData_of_X2Sigma_ball_uniform
import Theorems.hex_a3.hex_d1.Thm_Chemotaxis_Paper3_intervalDomainX2SigmaRealizationBounds_of_continuous
import Theorems.hex_7e.hex_bb.Thm_Chemotaxis_Paper3_weightedPerturbationCoeff_sub_norm_le_of_value_uxx_bounds

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.PDE.FractionalPower
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Same-order energy decay on the zero-mean strong space. -/
theorem unitIntervalLinearizedMass_fractionalPowerEnergy_le_exp
    (p : CM2Params) {uStar vStar gap sigma t : ℝ}
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (ht : 0 ≤ t) {a : ℕ → ℂ}
    (ha : Summable fun n : ℕ => fractionalPowerEnergyTerm 1 sigma a n)
    (ha0 : a 0 = 0) :
    (∑' n : ℕ,
        fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) t a) n) ≤
      Real.exp (-gap * t) ^ 2 *
        (∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma a n) := by
  have hpoint : ∀ n : ℕ,
      fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) t a) n ≤
        Real.exp (-gap * t) ^ 2 *
          fractionalPowerEnergyTerm 1 sigma a n := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp [fractionalPowerEnergyTerm, diagonalSemigroupCoeff, ha0]
    · have hg := hgap.2 n hn
      have hexp :
          Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n) ≤
            Real.exp (-gap * t) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      have hmode :
          (1 + unitIntervalNeumannSpectrum.eigenvalue n) ^ (0 : ℝ) *
              Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n) ≤
            Real.exp (-gap * t) := by simpa using hexp
      have hleft : 0 ≤
          (1 + unitIntervalNeumannSpectrum.eigenvalue n) ^ (0 : ℝ) *
            Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n) := by
        positivity
      simpa using
        unitIntervalLinearized_fractionalPowerEnergyTerm_le_of_mode
          p (sigma := sigma) (theta := 0) (t := t)
            (K := Real.exp (-gap * t)) n hmode hleft
  have hmajor : Summable fun n : ℕ =>
      Real.exp (-gap * t) ^ 2 * fractionalPowerEnergyTerm 1 sigma a n :=
    ha.mul_left _
  have hsum : Summable fun n : ℕ =>
      fractionalPowerEnergyTerm 1 sigma
        (diagonalSemigroupCoeff
          (unitIntervalLinearizedGrowth p uStar vStar) t a) n :=
    Summable.of_nonneg_of_le
      (fun n => fractionalPowerEnergyTerm_nonneg 1 sigma _ n)
      hpoint hmajor
  exact hsum.tsum_le_tsum hpoint hmajor |>.trans_eq (ha.tsum_mul_left _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Same-order norm decay on the zero-mean strong space. -/
theorem unitIntervalLinearizedMass_fractionalPowerNorm_le_exp
    (p : CM2Params) {uStar vStar gap sigma t : ℝ}
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (ht : 0 ≤ t) {a : ℕ → ℂ}
    (ha : Summable fun n : ℕ => fractionalPowerEnergyTerm 1 sigma a n)
    (ha0 : a 0 = 0) :
    Real.sqrt (∑' n : ℕ,
        fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) t a) n) ≤
      Real.exp (-gap * t) *
        Real.sqrt (∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma a n) := by
  have henergy := unitIntervalLinearizedMass_fractionalPowerEnergy_le_exp
    p hgap ht ha ha0
  have hroot := Real.sqrt_le_sqrt henergy
  have hexp : 0 ≤ Real.exp (-gap * t) := Real.exp_nonneg _
  calc
    Real.sqrt (∑' n : ℕ,
        fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) t a) n) ≤
        Real.sqrt (Real.exp (-gap * t) ^ 2 *
          (∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma a n)) := hroot
    _ = Real.exp (-gap * t) *
        Real.sqrt (∑' n : ℕ, fractionalPowerEnergyTerm 1 sigma a n) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hexp]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Same-order mass-constrained propagation preserves strong membership. -/
theorem unitIntervalLinearizedMass_fractionalPower_summable_exp
    (p : CM2Params) {uStar vStar gap sigma t : ℝ}
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (ht : 0 ≤ t) {a : ℕ → ℂ}
    (ha : Summable fun n : ℕ => fractionalPowerEnergyTerm 1 sigma a n)
    (ha0 : a 0 = 0) :
    Summable fun n : ℕ =>
      fractionalPowerEnergyTerm 1 sigma
        (diagonalSemigroupCoeff
          (unitIntervalLinearizedGrowth p uStar vStar) t a) n := by
  have hmajor : Summable fun n : ℕ =>
      Real.exp (-gap * t) ^ 2 * fractionalPowerEnergyTerm 1 sigma a n :=
    ha.mul_left _
  apply Summable.of_nonneg_of_le
    (fun n => fractionalPowerEnergyTerm_nonneg 1 sigma _ n)
    (fun n => ?_) hmajor
  by_cases hn : n = 0
  · subst n
    simp [fractionalPowerEnergyTerm, diagonalSemigroupCoeff, ha0]
  · have hg := hgap.2 n hn
    have hexp :
        Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n) ≤
          Real.exp (-gap * t) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hmode :
        (1 + unitIntervalNeumannSpectrum.eigenvalue n) ^ (0 : ℝ) *
            Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n) ≤
          Real.exp (-gap * t) := by simpa using hexp
    have hleft : 0 ≤
        (1 + unitIntervalNeumannSpectrum.eigenvalue n) ^ (0 : ℝ) *
          Real.exp (t * unitIntervalLinearizedGrowth p uStar vStar n) := by
      positivity
    simpa using
      unitIntervalLinearized_fractionalPowerEnergyTerm_le_of_mode
        p (sigma := sigma) (theta := 0) (t := t)
          (K := Real.exp (-gap * t)) n hmode hleft
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE.SectorialOperator
noncomputable section
namespace FullNonlinearRemainderL2Data
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem quadraticConstant_nonneg {rem : ℕ → ℝ}
    (H : FullNonlinearRemainderL2Data rem) :
    0 ≤ H.quadraticConstant := by
  unfold quadraticConstant
  exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (add_nonneg H.Kchem_nonneg H.Klog_nonneg)
end FullNonlinearRemainderL2Data
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
noncomputable section
namespace FullNonlinearRemainderFluxExpansionData
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Complete one-trajectory route-(a) Nemytskii coefficient estimate. -/
theorem coeffL2Norm_le {rem : ℕ → ℝ}
    (H : FullNonlinearRemainderFluxExpansionData rem) :
    Summable (fun n : ℕ => ‖(rem n : ℂ)‖ ^ 2) ∧
      Chemotaxis.PDE.SectorialOperator.coeffL2Norm
          (fun n => (rem n : ℂ)) ≤
        H.toL2Data.quadraticConstant *
          H.flux.bounds.M * H.flux.bounds.L :=
  H.toL2Data.coeffL2Norm_le
end FullNonlinearRemainderFluxExpansionData
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Uniform L12 self estimate.  The constant is fixed before the trajectory,
time slice, and local strong datum are quantified. -/
theorem paper3FullModeNonlinearRemainderCoeffM_uniform_self_bound
    {p : CM2Params} {sigma uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    ∀ {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ},
      IsPaper2ClassicalSolution intervalDomain p T u v →
      t ∈ Set.Ioo (0 : ℝ) T →
      p.m = 1 →
      IntervalDomainX2SigmaRealizationBounds sigma uStar (u t) →
      intervalDomainX2SigmaDistance sigma uStar (u t) ≤
        intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar →
      Summable (fun n : ℕ =>
        ‖((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v t n : ℝ) : ℂ)‖ ^ 2) ∧
      Chemotaxis.PDE.SectorialOperator.coeffL2Norm
          (fun n => ((paper3FullModeNonlinearRemainderCoeffM
            p uStar vStar u v t n : ℝ) : ℂ)) ≤
        intervalDomainX2SigmaUniformNemytskiiConstant
          p sigma uStar vStar heq *
            intervalDomainX2SigmaDistance sigma uStar (u t) ^ 2 := by
  intro T t u v hsol ht hm Hreal hsmall
  rcases exists_fullNonlinearRemainderFluxExpansionData_of_X2Sigma_ball_uniform
      hsol ht hm heq Hreal hsmall with ⟨H, hM, hL, hconst⟩
  have hcoeff := H.coeffL2Norm_le
  have hQ0 := H.toL2Data.quadraticConstant_nonneg
  let Cenv := intervalDomainX2SigmaC1Envelope sigma
  let d := intervalDomainX2SigmaDistance sigma uStar (u t)
  rw [hM, hL, hconst] at hcoeff
  refine ⟨hcoeff.1, ?_⟩
  calc
    _ ≤ paper3FluxExpansionFullQuadraticConstant p uStar vStar
          (paper3UniformSignalStrongConstant p uStar heq.u_pos)
          (paper3UniformLogisticTaylorConstant p heq) *
        (Cenv * d) * (Cenv * d) := by
      simpa [Cenv, d] using hcoeff.2
    _ ≤ intervalDomainX2SigmaUniformNemytskiiConstant
          p sigma uStar vStar heq * d ^ 2 := by
      dsimp [intervalDomainX2SigmaUniformNemytskiiConstant, Cenv]
      have hd : 0 ≤ d := by dsimp [d]; exact Real.sqrt_nonneg _
      nlinarith [sq_nonneg (intervalDomainX2SigmaC1Envelope sigma),
        sq_nonneg d, hQ0]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Uniform-constant version of the actual L12 estimate with the physical
realization record produced from strong membership and classical continuity. -/
theorem paper3FullModeNonlinearRemainderCoeffM_uniform_self_bound_of_mem
    {p : CM2Params} {sigma uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar) :
    ∀ {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ},
      IsPaper2ClassicalSolution intervalDomain p T u v →
      t ∈ Set.Ioo (0 : ℝ) T →
      3 / 4 < sigma →
      p.m = 1 →
      IntervalDomainX2SigmaPerturbation sigma uStar (u t) →
      intervalDomainX2SigmaDistance sigma uStar (u t) ≤
        intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar →
      Summable (fun n : ℕ =>
        ‖((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v t n : ℝ) : ℂ)‖ ^ 2) ∧
      Chemotaxis.PDE.SectorialOperator.coeffL2Norm
          (fun n => ((paper3FullModeNonlinearRemainderCoeffM
            p uStar vStar u v t n : ℝ) : ℂ)) ≤
        intervalDomainX2SigmaUniformNemytskiiConstant
          p sigma uStar vStar heq *
            intervalDomainX2SigmaDistance sigma uStar (u t) ^ 2 := by
  intro T t u v hsol ht hsigma hm hmem hsmall
  have hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one
    p hm hsol
  have hcont : Continuous (u t) :=
    Chemotaxis.Paper2.IntervalDomainM.solutionSlice_continuous hsolM ht
  have Hreal : IntervalDomainX2SigmaRealizationBounds sigma uStar (u t) :=
    intervalDomainX2SigmaRealizationBounds_of_continuous
      hsigma hcont hmem
  exact paper3FullModeNonlinearRemainderCoeffM_uniform_self_bound
    heq hsol ht hm Hreal hsmall
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Each physical strong perturbation coefficient is continuous on compact
positive-time windows. -/
theorem intervalDomainPerturbationCosineCoeff_continuousOn
    {p : CM2Params} {T a b uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hm : p.m = 1) (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (n : ℕ) :
    ContinuousOn
      (fun s => intervalDomainPerturbationCosineCoeff uStar (u s) n)
      (Set.Icc a b) := by
  have hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one
    p hm hsol
  have hmodal : ContinuousOn
      (fun s => paper3PerturbationCoeffM u uStar s n) (Set.Icc a b) :=
    (solutionCoeffM_continuousOn hsolM ha hab hbT n).sub
      continuousOn_const
  have hcast : ContinuousOn
      (fun s => ((paper3PerturbationCoeffM u uStar s n : ℝ) : ℂ))
      (Set.Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hmodal
  refine hcast.congr ?_
  intro s hs
  have hsT : s < T := lt_of_le_of_lt hs.2 hbT
  have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
  have hphi : IntervalIntegrable
      (fun x => intervalDomainLift (u s) x - uStar) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((hsol.regularity.2.2.2.2.1 s ⟨hs0, hsT⟩).1.1.continuousOn).sub
      continuousOn_const
  unfold intervalDomainPerturbationCosineCoeff
  exact congrArg (fun r : ℝ => (r : ℂ))
    (paper3PerturbationCoeffM_eq_cosineCoeff_sub_const n hphi).symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Strong distance is measurable on a positive-time window as soon as every
slice belongs to the fractional space.  This uses finite-mode approximation
in `CoeffL2`; no unproved product-Borel principle is invoked. -/
theorem intervalDomainX2SigmaDistance_aestronglyMeasurable_restrict_Ioo
    {p : CM2Params} {T a b sigma uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hm : p.m = 1) (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (hmem : ∀ s ∈ Set.Ioo a b,
      IntervalDomainX2SigmaPerturbation sigma uStar (u s)) :
    AEStronglyMeasurable
      (fun s => intervalDomainX2SigmaDistance sigma uStar (u s))
      (volume.restrict (Set.Ioo a b)) := by
  let c : ℝ → ℕ → ℂ := fun s =>
    if s ∈ Set.Ioo a b then
      intervalDomainPerturbationCosineCoeff uStar (u s)
    else 0
  have hcmem : ∀ s, Summable fun n : ℕ =>
      fractionalPowerEnergyTerm 1 sigma (c s) n := by
    intro s
    by_cases hs : s ∈ Set.Ioo a b
    · have hceq : c s =
          intervalDomainPerturbationCosineCoeff uStar (u s) := by
        dsimp [c]
        rw [if_pos hs]
      rw [hceq]
      exact hmem s hs
    · have hceq : c s = 0 := by
        dsimp [c]
        rw [if_neg hs]
      rw [hceq]
      simp [fractionalPowerEnergyTerm]
  have hcoordAE : ∀ n : ℕ, AEStronglyMeasurable
      (fun s => weightedCoeffSequence 1 sigma (c s) n)
      (volume.restrict (Set.Ioo a b)) := by
    intro n
    let actual : ℝ → ℂ := fun s => weightedCoeffSequence 1 sigma
      (intervalDomainPerturbationCosineCoeff uStar (u s)) n
    have hcoeff := intervalDomainPerturbationCosineCoeff_continuousOn
      (uStar := uStar) hsol hm ha hab hbT n
    have hactual : ContinuousOn actual (Set.Icc a b) := by
      unfold actual weightedCoeffSequence
      exact continuousOn_const.mul hcoeff
    have haeActual : AEStronglyMeasurable actual
        (volume.restrict (Set.Ioo a b)) :=
      (hactual.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo
    refine haeActual.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hceq : c s =
        intervalDomainPerturbationCosineCoeff uStar (u s) := by
      dsimp [c]
      rw [if_pos hs]
    rw [hceq]
  have hvec : AEStronglyMeasurable
      (fun s => weightedCoeffToLp 1 sigma (c s) (hcmem s))
      (volume.restrict (Set.Ioo a b)) :=
    aestronglyMeasurable_weightedCoeffToLp_of_ae
      1 sigma c hcmem hcoordAE
  have hnorm := continuous_norm.comp_aestronglyMeasurable hvec
  refine hnorm.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hceq : c s =
      intervalDomainPerturbationCosineCoeff uStar (u s) := by
    dsimp [c]
    rw [if_pos hs]
  rw [norm_weightedCoeffToLp]
  rw [hceq]
  rfl
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.Paper2.IntervalChiNegH1EnergyIdentity
open Chemotaxis.Paper2.IntervalChiNegH1LiftDeriv2Transfer
open Chemotaxis.Paper2.IntervalChiNegH1ChemDivRepresentative
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On every compact positive-time window, the physical perturbation is
continuous in the complete `X_2^sigma` coefficient realization. -/
theorem intervalDomainStrongCoeffTrajectory_continuousOn_strictSlab
    {p : CM2Params} {T sigma uStar a b : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (hsigma1 : sigma < 1) :
    ContinuousOn
      (intervalDomainStrongCoeffTrajectory p T sigma uStar hsigma1 u v hsol)
      (Set.Icc a b) := by
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : K ⊆ Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro z hz
    exact ⟨⟨lt_of_lt_of_le ha hz.1.1, lt_of_le_of_lt hz.1.2 hbT⟩, hz.2⟩
  have huJoint : ContinuousOn
      (Function.uncurry (fun r x => intervalDomainLift (u r) x)) K :=
    hsol.regularity.2.2.2.2.2.2.1.mono hsub
  have hFJoint : ContinuousOn
      (Function.uncurry (paper3UxxPhysicalRep p u v)) K := by
    simpa [K] using
      paper3UxxPhysicalRep_continuousOn_strictSlab hsol ha hab hbT
  have huUC : UniformContinuousOn
      (Function.uncurry (fun r x => intervalDomainLift (u r) x)) K :=
    hK.uniformContinuousOn_of_continuous huJoint
  have hFUC : UniformContinuousOn
      (Function.uncurry (paper3UxxPhysicalRep p u v)) K :=
    hK.uniformContinuousOn_of_continuous hFJoint
  rw [Metric.uniformContinuousOn_iff] at huUC hFUC
  rw [Metric.continuousOn_iff]
  intro t ht eps heps
  let eta : ℝ := eps / 5
  have heta : 0 < eta := by dsimp [eta]; linarith
  obtain ⟨δu, hδu, huMod⟩ := huUC eta heta
  obtain ⟨δF, hδF, hFMod⟩ := hFUC eta heta
  refine ⟨min δu δF, lt_min hδu hδF, ?_⟩
  intro s hs hst
  have htPos : t ∈ Set.Ioo (0 : ℝ) T :=
    ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hbT⟩
  have hsPos : s ∈ Set.Ioo (0 : ℝ) T :=
    ⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hbT⟩
  have hstu : dist s t < δu := lt_of_lt_of_le hst (min_le_left _ _)
  have hstF : dist s t < δF := lt_of_lt_of_le hst (min_le_right _ _)
  have huBound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |intervalDomainLift (u s) x - intervalDomainLift (u t) x| ≤ eta := by
    intro x hx
    have hdist : dist ((s, x) : ℝ × ℝ) ((t, x) : ℝ × ℝ) < δu := by
      rw [Prod.dist_eq]
      simpa using hstu
    have h := huMod (s, x) ⟨hs, hx⟩ (t, x) ⟨ht, hx⟩ hdist
    simpa [Function.uncurry, Real.dist_eq] using h.le
  have huxxBound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3UxxPhysicalRep p u v s x -
        paper3UxxPhysicalRep p u v t x| ≤ eta := by
    intro x hx
    have hdist : dist ((s, x) : ℝ × ℝ) ((t, x) : ℝ × ℝ) < δF := by
      rw [Prod.dist_eq]
      simpa using hstF
    have h := hFMod (s, x) ⟨hs, hx⟩ (t, x) ⟨ht, hx⟩ hdist
    change dist (paper3UxxPhysicalRep p u v s x)
      (paper3UxxPhysicalRep p u v t x) < eta at h
    rw [Real.dist_eq] at h
    exact h.le
  rw [intervalDomainStrongCoeffTrajectory_of_mem hsol hsigma1 hsPos,
    intervalDomainStrongCoeffTrajectory_of_mem hsol hsigma1 htPos,
    dist_eq_norm]
  have hnorm := weightedPerturbationCoeff_sub_norm_le_of_value_uxx_bounds
    (uStar := uStar) hsol hsPos htPos hsigma1.le heta.le huBound huxxBound
  exact hnorm.trans_lt (by dsimp [eta]; linarith)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainX2SigmaDistance_continuousOn_strictSlab
    {p : CM2Params} {T sigma uStar a b : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (hsigma1 : sigma < 1) :
    ContinuousOn
      (fun t => intervalDomainX2SigmaDistance sigma uStar (u t))
      (Set.Icc a b) := by
  have hvec := intervalDomainStrongCoeffTrajectory_continuousOn_strictSlab
    (uStar := uStar) hsol ha hab hbT hsigma1
  have hnorm := continuous_norm.comp_continuousOn hvec
  refine hnorm.congr ?_
  intro t ht
  have htPos : t ∈ Set.Ioo (0 : ℝ) T :=
    ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hbT⟩
  change intervalDomainX2SigmaDistance sigma uStar (u t) =
    ‖intervalDomainStrongCoeffTrajectory
      p T sigma uStar hsigma1 u v hsol t‖
  rw [intervalDomainStrongCoeffTrajectory_of_mem hsol hsigma1 htPos]
  erw [norm_weightedCoeffToLp]
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainX2SigmaDistance_continuousOn_positive
    {p : CM2Params} {T sigma uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hsigma1 : sigma < 1) :
    ContinuousOn
      (fun t => intervalDomainX2SigmaDistance sigma uStar (u t))
      (Set.Ioo (0 : ℝ) T) := by
  intro t ht
  let a : ℝ := t / 2
  let b : ℝ := (t + T) / 2
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hab : a ≤ b := by dsimp [a, b]; linarith [ht.1, ht.2]
  have hbT : b < T := by dsimp [b]; linarith [ht.2]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hslab := intervalDomainX2SigmaDistance_continuousOn_strictSlab
    (uStar := uStar) hsol ha hab hbT hsigma1
  have hatmem : Set.Icc a b ∈ nhds t := Icc_mem_nhds hat htb
  exact (hslab.continuousAt hatmem).continuousWithinAt
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A global classical orbit has continuous `X_2^sigma` size at every
strictly positive time. -/
theorem intervalDomainX2SigmaDistance_continuousOn_global_positive
    {p : CM2Params} {sigma uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomain p u v)
    (hsigma1 : sigma < 1) :
    ContinuousOn
      (fun t => intervalDomainX2SigmaDistance sigma uStar (u t))
      (Set.Ioi (0 : ℝ)) := by
  intro t ht
  have ht0 : 0 < t := by simpa only [Set.mem_Ioi] using ht
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have htT : t < T := by dsimp [T]; linarith
  have htmem : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hlocal := intervalDomainX2SigmaDistance_continuousOn_positive
    (uStar := uStar) (hglobal T hT) hsigma1
  exact (hlocal.continuousAt (isOpen_Ioo.mem_nhds htmem)).continuousWithinAt
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Translating a global positive-time orbit to a positive restart produces a
continuous scalar trajectory on the closed half-line. -/
theorem intervalDomainX2SigmaDistance_shift_continuousOn_Ici
    {p : CM2Params} {sigma uStar a : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomain p u v)
    (hsigma1 : sigma < 1) (ha : 0 < a) :
    ContinuousOn
      (fun tau => intervalDomainX2SigmaDistance sigma uStar (u (a + tau)))
      (Set.Ici (0 : ℝ)) := by
  have hpositive := intervalDomainX2SigmaDistance_continuousOn_global_positive
    (uStar := uStar) hglobal hsigma1
  exact hpositive.comp
    (continuousOn_const.add continuousOn_id)
    (fun tau htau => by
      change 0 < a + tau
      have htau0 : 0 ≤ tau := by simpa only [Set.mem_Ici] using htau
      linarith)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A continuous scalar orbit can be multiplied into the integrable
`(t-s)^(-theta)` Duhamel singularity.  No a priori global bound is needed:
continuity on each compact time interval supplies the bounded multiplier. -/
theorem singularQuadraticSource_intervalIntegrable_of_continuous
    {size : ℝ → ℝ} {theta omega t : ℝ}
    (htheta1 : theta < 1) (ht : 0 ≤ t)
    (hcont : ContinuousOn size (Set.Ici (0 : ℝ))) :
    IntervalIntegrable
      (fun s : ℝ =>
        (t - s) ^ (-theta) * Real.exp (-omega * (t - s)) * size s ^ 2)
      volume 0 t := by
  have hpow : IntervalIntegrable (fun r : ℝ => r ^ (-theta)) volume 0 t :=
    rpow_neg_intervalIntegrable htheta1
  have hpowComp : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-theta))
      volume 0 t := by
    simpa using (hpow.comp_sub_left t).symm
  have hexp : ContinuousOn (fun s : ℝ => Real.exp (-omega * (t - s)))
      (Set.uIcc (0 : ℝ) t) := by
    fun_prop
  have hkernel := hpowComp.mul_continuousOn hexp
  have hsize : ContinuousOn (fun s : ℝ => size s ^ 2)
      (Set.uIcc (0 : ℝ) t) := by
    rw [Set.uIcc_of_le ht]
    exact (hcont.mono (fun s hs => hs.1)).pow 2
  simpa [mul_assoc] using hkernel.mul_continuousOn hsize
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.IntervalNeumannFullKernel
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The scalar quadratic convolution remains integrable on the
mass-constrained subspace.  Only positivity of the nonzero-mode gap enters
this analytic statement. -/
theorem paper3MassStrongQuadraticKernel_intervalIntegrable_of_local_ball
    {p : CM2Params} {T a t sigma uStar vStar gap K R : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hm : p.m = 1) (ha : 0 < a) (hat : a ≤ t) (htT : t < T)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hmem : ∀ s ∈ Set.Ioo a t,
      IntervalDomainX2SigmaPerturbation sigma uStar (u s))
    (hsmall : ∀ s ∈ Set.Ioo a t,
      intervalDomainX2SigmaDistance sigma uStar (u s) ≤ R) :
    IntervalIntegrable
      (fun s =>
        unitIntervalLinearizedStrongSmoothingConstant
            p uStar vStar gap sigma *
          (t - s) ^ (-sigma) *
          Real.exp (-(gap / 2) * (t - s)) *
            (K * intervalDomainX2SigmaDistance sigma uStar (u s) ^ 2))
      volume a t := by
  let C := unitIntervalLinearizedStrongSmoothingConstant
    p uStar vStar gap sigma
  let size : ℝ → ℝ := fun s =>
    intervalDomainX2SigmaDistance sigma uStar (u s)
  let source : ℝ → ℝ := fun s =>
    C * (t - s) ^ (-sigma) * Real.exp (-(gap / 2) * (t - s)) *
      (K * size s ^ 2)
  let major : ℝ → ℝ := fun s =>
    (K * R ^ 2) *
      Chemotaxis.PDE.restartedSmoothingKernel C sigma (gap / 2) (t - s)
  have hC : 0 < C := by
    simpa [C] using unitIntervalLinearizedStrongSmoothingConstant_pos
      p hgap.1 hsigma
  have hsizeAE : AEStronglyMeasurable size
      (volume.restrict (Set.Ioo a t)) := by
    simpa [size] using
      intervalDomainX2SigmaDistance_aestronglyMeasurable_restrict_Ioo
        hsol hm ha hat htT hmem
  have hkernelCont : ContinuousOn
      (fun s => C * (t - s) ^ (-sigma) *
        Real.exp (-(gap / 2) * (t - s))) (Set.Ioo a t) := by
    have hbase : ContinuousOn (fun s : ℝ => t - s) (Set.Ioo a t) :=
      (continuous_const.sub continuous_id).continuousOn
    have hrpow : ContinuousOn (fun s : ℝ => (t - s) ^ (-sigma))
        (Set.Ioo a t) :=
      hbase.rpow_const (fun s hs => Or.inl (sub_ne_zero.mpr (ne_of_gt hs.2)))
    exact (continuousOn_const.mul hrpow).mul (by fun_prop)
  have hkernelAE : AEStronglyMeasurable
      (fun s => C * (t - s) ^ (-sigma) *
        Real.exp (-(gap / 2) * (t - s)))
      (volume.restrict (Set.Ioo a t)) :=
    hkernelCont.aestronglyMeasurable measurableSet_Ioo
  have hsourceAE : AEStronglyMeasurable source
      (volume.restrict (Set.Ioo a t)) := by
    have hprod := hkernelAE.mul ((hsizeAE.pow 2).const_mul K)
    refine hprod.congr ?_
    filter_upwards [] with s
    dsimp [source, size]
  have hkernel : IntervalIntegrable
      (Chemotaxis.PDE.restartedSmoothingKernel C sigma (gap / 2))
      volume 0 (t - a) :=
    Chemotaxis.PDE.restartedSmoothingKernel_intervalIntegrable_positive
      hsigma hsigma1 (by linarith [hgap.1]) (sub_nonneg.mpr hat)
  have hkernelComp : IntervalIntegrable
      (fun s => Chemotaxis.PDE.restartedSmoothingKernel
        C sigma (gap / 2) (t - s)) volume a t := by
    simpa using (hkernel.comp_sub_left t).symm
  have hmajor : IntervalIntegrable major volume a t := by
    simpa [major] using hkernelComp.const_mul (K * R ^ 2)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hat]
  apply Integrable.mono'
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hat).mp hmajor)
    hsourceAE
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hsize0 : 0 ≤ size s := by
    dsimp [size, intervalDomainX2SigmaDistance]
    exact Real.sqrt_nonneg _
  have hsq : size s ^ 2 ≤ R ^ 2 := by
    nlinarith [hsmall s hs]
  have hsource0 : 0 ≤ source s := by
    dsimp [source]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hC.le
          (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))
        (Real.exp_nonneg _))
      (mul_nonneg hK (sq_nonneg _))
  rw [Real.norm_eq_abs, abs_of_nonneg hsource0]
  dsimp [source, major, Chemotaxis.PDE.restartedSmoothingKernel]
  have hrpow : 0 ≤ (t - s) ^ (-sigma) :=
    Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
  have hexp : 0 ≤ Real.exp (-(gap / 2) * (t - s)) := Real.exp_nonneg _
  have hfactor : 0 ≤ C * (t - s) ^ (-sigma) *
      Real.exp (-(gap / 2) * (t - s)) := by
    exact mul_nonneg (mul_nonneg hC.le hrpow) hexp
  calc
    C * (t - s) ^ (-sigma) * Real.exp (-(gap / 2) * (t - s)) *
        (K * size s ^ 2) ≤
      C * (t - s) ^ (-sigma) * Real.exp (-(gap / 2) * (t - s)) *
        (K * R ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsq hK) hfactor
    _ ≤ (K * R ^ 2) *
        (C * (1 + (t - s) ^ (-sigma)) *
          Real.exp (-(gap / 2) * (t - s))) := by
      have hone : (t - s) ^ (-sigma) ≤ 1 + (t - s) ^ (-sigma) := by
        linarith
      nlinarith [mul_nonneg hK (sq_nonneg R),
        mul_nonneg hC.le hexp,
        mul_nonneg (add_nonneg zero_le_one hrpow) hexp]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Exact complete-space restart identity on the physical mass hyperplane. -/
theorem paper3MassStrongDuhamel_restart_eq
    {p : CM2Params} {T a t sigma uStar vStar gap : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (ha : 0 < a) (hat : a ≤ t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomain u uStar)
    (hma : IntervalDomainX2SigmaPerturbation sigma uStar (u a))
    (hmt : IntervalDomainX2SigmaPerturbation sigma uStar (u t))
    (hN : ∀ s ∈ Set.Ioo a t, Summable fun n : ℕ =>
      ‖((paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v s n : ℝ) : ℂ)‖ ^ 2)
    (hint : IntervalIntegrable
      (paper3MassStrongDuhamelIntegrand
        p ha0 hb0 u v heq hgap hsigma hN) volume a t) :
    weightedCoeffToLp 1 sigma
        (intervalDomainPerturbationCosineCoeff uStar (u t)) hmt =
      weightedCoeffToLp 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) (t - a)
            (intervalDomainPerturbationCosineCoeff uStar (u a)))
          (unitIntervalLinearizedMass_fractionalPower_summable_exp
            p hgap (sub_nonneg.mpr hat) hma
              (intervalDomainPerturbationCosineCoeff_zero_of_physicalMass
                hsol
                  (show a ∈ Set.Ioo (0 : ℝ) T from
                    ⟨ha, lt_of_le_of_lt hat htT⟩)
                  hmass)) +
        ∫ s in a..t,
          paper3MassStrongDuhamelIntegrand
            p ha0 hb0 u v heq hgap hsigma hN s := by
  have hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one
    p hm hsol
  have haT : a < T := lt_of_le_of_lt hat htT
  have ht0 : 0 < t := lt_of_lt_of_le ha hat
  have hphiA : IntervalIntegrable
      (fun x => intervalDomainLift (u a) x - uStar) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((hsol.regularity.2.2.2.2.1 a ⟨ha, haT⟩).1.1.continuousOn).sub
      continuousOn_const
  have hphiT : IntervalIntegrable
      (fun x => intervalDomainLift (u t) x - uStar) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1.continuousOn).sub
      continuousOn_const
  apply weightedCoeffToLp_mild_eq
    (hsource := paper3WindowedNonlinearCoeff_mass_X2SigmaSummable
      p ha0 hb0 u v heq hgap hsigma hN)
    (hint := hint)
  intro n
  have hmodal := paper3PerturbationCoeffM_full_restart
    (uStar := uStar) (vStar := vStar) hsolM ha hat htT n
  have hcast := congrArg (fun r : ℝ => (r : ℂ)) hmodal
  push_cast at hcast
  rw [← intervalIntegral.integral_ofReal] at hcast
  have hwindow :
      (∫ s in a..t,
        diagonalSemigroupCoeff
          (unitIntervalLinearizedGrowth p uStar vStar) (t - s)
          (paper3WindowedNonlinearCoeff p uStar vStar a t u v s) n) =
      ∫ s in a..t,
        ((Real.exp ((t - s) *
              unitIntervalLinearizedGrowth p uStar vStar n) *
            paper3FullModeNonlinearRemainderCoeffM
              p uStar vStar u v s n : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne t] with s hst hs
    rw [Set.uIoc_of_le hat] at hs
    have hsopen : s ∈ Set.Ioo a t := ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
    simp [diagonalSemigroupCoeff, paper3WindowedNonlinearCoeff, hsopen]
  rw [hwindow]
  unfold intervalDomainPerturbationCosineCoeff
  unfold diagonalSemigroupCoeff
  simp only
  rw [← paper3PerturbationCoeffM_eq_cosineCoeff_sub_const n hphiT,
    ← paper3PerturbationCoeffM_eq_cosineCoeff_sub_const n hphiA]
  simpa [diagonalSemigroupCoeff] using hcast
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The exact mass-constrained restart identity yields the same singular
quadratic Duhamel inequality, with the linear estimate restricted to nonzero
modes. -/
theorem paper3MassStrongDuhamel_restart_quadratic_norm_le
    {p : CM2Params} {T a t sigma uStar vStar gap B K : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ} {size : ℝ → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (ha : 0 < a) (hat : a ≤ t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomain u uStar)
    (hma : IntervalDomainX2SigmaPerturbation sigma uStar (u a))
    (hmt : IntervalDomainX2SigmaPerturbation sigma uStar (u t))
    (hN : ∀ s ∈ Set.Ioo a t, Summable fun n : ℕ =>
      ‖((paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v s n : ℝ) : ℂ)‖ ^ 2)
    (hB : 0 ≤ B)
    (hNnormB : ∀ s ∈ Set.Ioo a t,
      coeffL2Norm (fun n =>
        ((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v s n : ℝ) : ℂ)) ≤ B)
    (hK : 0 ≤ K)
    (hNquad : ∀ s ∈ Set.Ioo a t,
      coeffL2Norm (fun n =>
        ((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v s n : ℝ) : ℂ)) ≤ K * size s ^ 2)
    (hquadInt : IntervalIntegrable
      (fun s =>
        unitIntervalLinearizedStrongSmoothingConstant
            p uStar vStar gap sigma *
          (t - s) ^ (-sigma) *
          Real.exp (-(gap / 2) * (t - s)) * (K * size s ^ 2))
      volume a t) :
    intervalDomainX2SigmaDistance sigma uStar (u t) ≤
      Real.exp (-gap * (t - a)) *
          intervalDomainX2SigmaDistance sigma uStar (u a) +
        ∫ s in a..t,
          unitIntervalLinearizedStrongSmoothingConstant
              p uStar vStar gap sigma *
            (t - s) ^ (-sigma) *
            Real.exp (-(gap / 2) * (t - s)) * (K * size s ^ 2) := by
  have hint := paper3MassStrongDuhamelIntegrand_intervalIntegrable
    hsol hm ha0 hb0 ha hat htT heq hgap hsigma hsigma1 hN hB hNnormB
  have hmild := paper3MassStrongDuhamel_restart_eq
    hsol hm ha0 hb0 ha hat htT heq hgap hsigma hmass hma hmt hN hint
  have hzeroA := intervalDomainPerturbationCosineCoeff_zero_of_physicalMass
    hsol
      (show a ∈ Set.Ioo (0 : ℝ) T from
        ⟨ha, lt_of_le_of_lt hat htT⟩)
      hmass
  let linear : CoeffL2 := weightedCoeffToLp 1 sigma
    (diagonalSemigroupCoeff
      (unitIntervalLinearizedGrowth p uStar vStar) (t - a)
      (intervalDomainPerturbationCosineCoeff uStar (u a)))
    (unitIntervalLinearizedMass_fractionalPower_summable_exp
      p hgap (sub_nonneg.mpr hat) hma hzeroA)
  have hlinear : ‖linear‖ ≤ Real.exp (-gap * (t - a)) *
      intervalDomainX2SigmaDistance sigma uStar (u a) := by
    rw [show ‖linear‖ = Real.sqrt (∑' n : ℕ,
        fractionalPowerEnergyTerm 1 sigma
          (diagonalSemigroupCoeff
            (unitIntervalLinearizedGrowth p uStar vStar) (t - a)
            (intervalDomainPerturbationCosineCoeff uStar (u a))) n) by
      exact norm_weightedCoeffToLp _ _ _ _]
    simpa [intervalDomainX2SigmaDistance] using
      unitIntervalLinearizedMass_fractionalPowerNorm_le_exp
        p hgap (sub_nonneg.mpr hat) hma hzeroA
  have hintegral :
      ‖∫ s in a..t,
          paper3MassStrongDuhamelIntegrand
            p ha0 hb0 u v heq hgap hsigma hN s‖ ≤
        ∫ s in a..t,
          unitIntervalLinearizedStrongSmoothingConstant
              p uStar vStar gap sigma *
            (t - s) ^ (-sigma) *
            Real.exp (-(gap / 2) * (t - s)) * (K * size s ^ 2) := by
    apply intervalIntegral.norm_integral_le_of_norm_le hat
      (Filter.Eventually.of_forall fun s hs => ?_) hquadInt
    by_cases hst : s = t
    · subst s
      have hnot : t ∉ Set.Ioo a t := by simp
      have hintegrand : paper3MassStrongDuhamelIntegrand
          p ha0 hb0 u v heq hgap hsigma hN t = 0 := by
        ext n
        change paper3MassStrongDuhamelIntegrand
          p ha0 hb0 u v heq hgap hsigma hN t n = (0 : ℂ)
        simp [paper3MassStrongDuhamelIntegrand, weightedCoeffSequence,
          diagonalSemigroupCoeff, paper3WindowedNonlinearCoeff, hnot]
      rw [hintegrand, norm_zero]
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (unitIntervalLinearizedStrongSmoothingConstant_pos
              p hgap.1 hsigma).le
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))
          (Real.exp_nonneg _))
        (mul_nonneg hK (sq_nonneg _))
    · have hsopen : s ∈ Set.Ioo a t :=
        ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
      have hsmooth := paper3MassStrongDuhamelIntegrand_norm_le
        p ha0 hb0 u v heq hgap hsigma hN hs
      exact hsmooth.trans (mul_le_mul_of_nonneg_left
        (hNquad s hsopen)
        (mul_nonneg
          (mul_nonneg
            (unitIntervalLinearizedStrongSmoothingConstant_pos
              p hgap.1 hsigma).le
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))
          (Real.exp_nonneg _)))
  rw [show intervalDomainX2SigmaDistance sigma uStar (u t) =
      ‖weightedCoeffToLp 1 sigma
        (intervalDomainPerturbationCosineCoeff uStar (u t)) hmt‖ by
    symm
    simpa [intervalDomainX2SigmaDistance] using
      norm_weightedCoeffToLp 1 sigma
        (intervalDomainPerturbationCosineCoeff uStar (u t)) hmt]
  rw [hmild]
  exact (norm_add_le _ _).trans (add_le_add hlinear hintegral)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Actual local strong Duhamel inequality for the minimal chemotaxis model.
The positivity radius and the route-(a) `H¹` flux estimate are inherited from
the faithful local Nemytskii theorem; the mass premise is used only to remove
the neutral mode. -/
theorem paper3MassStrongDuhamel_restart_actual_local_norm_le
    {p : CM2Params} {T a t sigma uStar vStar gap : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0)
    (ha : 0 < a) (hat : a ≤ t) (htT : t < T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomain u uStar)
    (hmem : ∀ s ∈ Set.Icc a t,
      IntervalDomainX2SigmaPerturbation sigma uStar (u s))
    (hsmall : ∀ s ∈ Set.Ioo a t,
      intervalDomainX2SigmaDistance sigma uStar (u s) ≤
        intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar) :
    intervalDomainX2SigmaDistance sigma uStar (u t) ≤
      Real.exp (-gap * (t - a)) *
          intervalDomainX2SigmaDistance sigma uStar (u a) +
        ∫ s in a..t,
          unitIntervalLinearizedStrongSmoothingConstant
              p uStar vStar gap sigma *
            (t - s) ^ (-sigma) *
            Real.exp (-(gap / 2) * (t - s)) *
            (intervalDomainX2SigmaUniformNemytskiiConstant
                p sigma uStar vStar heq *
              intervalDomainX2SigmaDistance sigma uStar (u s) ^ 2) := by
  have hsigma : 0 < sigma := by linarith
  let K := intervalDomainX2SigmaUniformNemytskiiConstant
    p sigma uStar vStar heq
  let R := intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar
  have hK : 0 ≤ K := by
    exact (intervalDomainX2SigmaUniformNemytskiiConstant_pos
      p sigma uStar vStar heq).le
  have hR : 0 ≤ R := by
    exact (intervalDomainX2SigmaLocalNemytskiiRadius_pos heq.u_pos).le
  have hNdata : ∀ s ∈ Set.Ioo a t,
      Summable (fun n : ℕ =>
        ‖((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v s n : ℝ) : ℂ)‖ ^ 2) ∧
      coeffL2Norm (fun n =>
        ((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v s n : ℝ) : ℂ)) ≤
        K * intervalDomainX2SigmaDistance sigma uStar (u s) ^ 2 := by
    intro s hs
    have hsTime : s ∈ Set.Ioo (0 : ℝ) T :=
      ⟨lt_trans ha hs.1, lt_trans hs.2 htT⟩
    have hmems := hmem s (Set.Ioo_subset_Icc_self hs)
    have hsmallS : intervalDomainX2SigmaDistance sigma uStar (u s) ≤
        intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar := hsmall s hs
    simpa [K] using
      paper3FullModeNonlinearRemainderCoeffM_uniform_self_bound_of_mem
        heq hsol hsTime hsigmaStrong hm hmems hsmallS
  let B := K * R ^ 2
  have hB : 0 ≤ B := mul_nonneg hK (sq_nonneg R)
  have hNnormB : ∀ s ∈ Set.Ioo a t,
      coeffL2Norm (fun n =>
        ((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v s n : ℝ) : ℂ)) ≤ B := by
    intro s hs
    have hd0 : 0 ≤ intervalDomainX2SigmaDistance sigma uStar (u s) :=
      Real.sqrt_nonneg _
    have hsq : intervalDomainX2SigmaDistance sigma uStar (u s) ^ 2 ≤
        R ^ 2 := by
      nlinarith [hsmall s hs]
    exact (hNdata s hs).2.trans
      (mul_le_mul_of_nonneg_left hsq hK)
  have hquadInt :=
    paper3MassStrongQuadraticKernel_intervalIntegrable_of_local_ball
      hsol hm ha hat htT hgap hsigma hsigma1 hK hR
      (fun s hs => hmem s (Set.Ioo_subset_Icc_self hs)) hsmall
  have hbase := paper3MassStrongDuhamel_restart_quadratic_norm_le
    hsol hm ha0 hb0 ha hat htT heq hgap hsigma hsigma1 hmass
    (hmem a ⟨le_rfl, hat⟩) (hmem t ⟨hat, le_rfl⟩)
    (fun s hs => (hNdata s hs).1) hB hNnormB hK
    (fun s hs => (hNdata s hs).2) hquadInt
  simpa [K] using hbase
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {sigma uStar vStar gap a radius : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomain p u v)
    (hm : p.m = 1) (ha0 : p.a = 0) (hb0 : p.b = 0) (ha : 0 < a)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hgap : UnitIntervalLinearMassSpectralGap p uStar vStar gap)
    (hsigmaStrong : 3 / 4 < sigma) (hsigma1 : sigma < 1)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomain u uStar)
    (hradius : 0 < radius)
    (hradiusPositivity :
      radius ≤ intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar)
    (hquadratic :
      (unitIntervalLinearizedStrongSmoothingConstant
          p uStar vStar gap sigma *
        intervalDomainX2SigmaUniformNemytskiiConstant
          p sigma uStar vStar heq) * radius ^ 2 *
          reservedSingularKernelMass sigma (gap / 2 - gap / 4) ≤
        radius / 4)
    (hrestart :
      intervalDomainX2SigmaDistance sigma uStar (u a) ≤ radius / 2) :
    ∀ tau, 0 ≤ tau →
      intervalDomainX2SigmaDistance sigma uStar (u (a + tau)) ≤
        radius * Real.exp (-(gap / 4) * tau) := by
  let size : ℝ → ℝ := fun tau =>
    intervalDomainX2SigmaDistance sigma uStar (u (a + tau))
  let C : ℝ := unitIntervalLinearizedStrongSmoothingConstant
    p uStar vStar gap sigma
  let K : ℝ := intervalDomainX2SigmaUniformNemytskiiConstant
    p sigma uStar vStar heq
  let positivityRadius : ℝ :=
    intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar
  have hsigma0 : 0 < sigma := by linarith
  have hgap0 : 0 < gap := hgap.1
  have hC0 : 0 < C := by
    simpa [C] using unitIntervalLinearizedStrongSmoothingConstant_pos
      p hgap0 hsigma0
  have hK0 : 0 < K := by
    simpa [K] using
      intervalDomainX2SigmaUniformNemytskiiConstant_pos
        p sigma uStar vStar heq
  have hposRadius0 : 0 < positivityRadius := by
    simpa [positivityRadius] using
      intervalDomainX2SigmaLocalNemytskiiRadius_pos heq.u_pos
  have hsizeCont : ContinuousOn size (Set.Ici (0 : ℝ)) := by
    simpa [size] using
      intervalDomainX2SigmaDistance_shift_continuousOn_Ici
        (uStar := uStar) hglobal hsigma1 ha
  let H : WeightedQuadraticDuhamelData size :=
    { theta := sigma
      smoothingRate := gap / 2
      delta := gap
      rate := gap / 4
      linearConst := 1
      nonlinearConst := C * K
      datum := size 0
      radius := radius
      positivityRadius := positivityRadius
      theta_pos := hsigma0
      theta_lt_one := hsigma1
      rate_pos := by linarith
      rate_lt_smoothingRate := by linarith
      rate_le_delta := by linarith
      linearConst_nonneg := by norm_num
      nonlinearConst_nonneg := mul_nonneg hC0.le hK0.le
      datum_nonneg := by
        dsimp [size]
        exact Real.sqrt_nonneg _
      radius_pos := hradius
      positivityRadius_pos := hposRadius0
      radius_le_positivityRadius := by
        simpa [positivityRadius] using hradiusPositivity
      size_nonneg := by
        intro tau _htau
        dsimp [size]
        exact Real.sqrt_nonneg _
      size_continuous := hsizeCont
      source_integrable := by
        intro tau htau
        exact singularQuadraticSource_intervalIntegrable_of_continuous
          hsigma1 htau hsizeCont
      size_zero_le := by simp
      duhamel_bound := by
        intro tau htau hlocal
        let T : ℝ := a + tau + 1
        have hT : 0 < T := by dsimp [T]; linarith
        have haTerminal : a ≤ a + tau := by linarith
        have hterminalT : a + tau < T := by dsimp [T]; linarith
        have hsol := hglobal T hT
        have hmem : ∀ s ∈ Set.Icc a (a + tau),
            IntervalDomainX2SigmaPerturbation sigma uStar (u s) := by
          intro s hs
          apply intervalDomainX2SigmaPerturbation_of_classical_positive
            hsol ⟨by linarith [ha, hs.1], by linarith [hs.2, hterminalT]⟩
            hsigma1.le
        have hsmall : ∀ s ∈ Set.Ioo a (a + tau),
            intervalDomainX2SigmaDistance sigma uStar (u s) ≤
              intervalDomainX2SigmaLocalNemytskiiRadius sigma uStar := by
          intro s hs
          let q : ℝ := s - a
          have hq : q ∈ Set.Icc (0 : ℝ) tau := by
            dsimp [q]
            constructor <;> linarith [hs.1, hs.2]
          have hqBound := hlocal q hq
          simpa [size, q, positivityRadius] using hqBound
        have hduh := paper3MassStrongDuhamel_restart_actual_local_norm_le
          hsol hm ha0 hb0 ha haTerminal hterminalT heq hgap
          hsigmaStrong hsigma1 hmass hmem hsmall
        let physicalIntegrand : ℝ → ℝ := fun s =>
          C * ((a + tau) - s) ^ (-sigma) *
            Real.exp (-(gap / 2) * ((a + tau) - s)) *
              (K * intervalDomainX2SigmaDistance sigma uStar (u s) ^ 2)
        let shiftedIntegrand : ℝ → ℝ := fun q =>
          (tau - q) ^ (-sigma) *
            Real.exp (-(gap / 2) * (tau - q)) * size q ^ 2
        have hintegralShift :
            (∫ s in a..a + tau, physicalIntegrand s) =
              C * K * (∫ q in (0 : ℝ)..tau, shiftedIntegrand q) := by
          calc
            (∫ s in a..a + tau, physicalIntegrand s) =
                ∫ q in (0 : ℝ)..tau, physicalIntegrand (q + a) := by
              symm
              simpa only [zero_add, add_zero, add_comm] using
                intervalIntegral.integral_comp_add_right
                  (a := (0 : ℝ)) (b := tau) physicalIntegrand a
            _ = ∫ q in (0 : ℝ)..tau, (C * K) * shiftedIntegrand q := by
              refine intervalIntegral.integral_congr (fun q _hq => ?_)
              dsimp [physicalIntegrand, shiftedIntegrand, size]
              rw [show a + tau - (q + a) = tau - q by ring,
                show q + a = a + q by ring]
              ring
            _ = C * K * (∫ q in (0 : ℝ)..tau, shiftedIntegrand q) := by
              rw [intervalIntegral.integral_const_mul]
        change size tau ≤
          1 * Real.exp (-gap * tau) * size 0 +
            C * K * (∫ q in (0 : ℝ)..tau,
              (tau - q) ^ (-sigma) *
                Real.exp (-(gap / 2) * (tau - q)) * size q ^ 2)
        have hduh' : size tau ≤
            Real.exp (-gap * tau) * size 0 +
              ∫ s in a..a + tau, physicalIntegrand s := by
          simpa [size, C, K, physicalIntegrand] using hduh
        rw [hintegralShift] at hduh'
        simpa [shiftedIntegrand] using hduh'
      datum_small := by
        simpa [size] using hrestart
      quadratic_small := by
        simpa [C, K] using hquadratic }
  simpa [size] using H.exponential_bound
