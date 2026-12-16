-- Prove2me | solution 1 for Chemotaxis.Paper3.weightedPerturbationCoeff_sub_norm_le_of_value_uxx_bounds
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:53:19.564599+00:00
-- url     : https://prove2.me/submissions/86f25163-bb81-41cf-aac7-6b7d15899bac

import Definitions.hex_25.hex_56.Def_Chemotaxis_Paper3_IntervalDomainNonlinearStrongEstimate
import Definitions.hex_39.hex_ec.Def_Chemotaxis_Paper3_IntervalDomainStrongTimeContinuity
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.PDE
open Chemotaxis.PDE.ResolventEstimate
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Subtractivity under the same minimal interval-integrability hypothesis. -/
theorem cosineCoeffs_sub_of_intervalIntegrable
    {f g : ℝ → ℝ} (k : ℕ)
    (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) :
    cosineCoeffs (fun x => f x - g x) k =
      cosineCoeffs f k - cosineCoeffs g k := by
  have hneg : IntervalIntegrable (fun x => -g x) volume 0 1 := hg.neg
  rw [show (fun x => f x - g x) = (fun x => f x + (-g x)) by
    funext x
    ring]
  rw [cosineCoeffs_add_of_intervalIntegrable k hf hneg]
  rw [show cosineCoeffs (fun x => -g x) k = -cosineCoeffs g k by
    simpa using cosineCoeffs_const_mul_of_intervalIntegrable (-1) k hg]
  ring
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem fractionalPowerEnergy_tsum_le_graphCoeffs
    {sigma : ℝ} (hsigma1 : sigma ≤ 1)
    {a b : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖ ^ 2)
    (hb : Summable fun n => ‖b n‖ ^ 2)
    (hrel : ∀ n, b n = -((neumannEigenvalue 1 n : ℝ) : ℂ) * a n) :
    (∑' n, fractionalPowerEnergyTerm 1 sigma a n) ≤
      2 * (∑' n, ‖a n‖ ^ 2) + 2 * (∑' n, ‖b n‖ ^ 2) := by
  have henergy := fractionalPowerEnergy_summable_of_graphCoeffs
    hsigma1 ha hb hrel
  have hmajor : Summable fun n =>
      2 * ‖a n‖ ^ 2 + 2 * ‖b n‖ ^ 2 :=
    (ha.mul_left 2).add (hb.mul_left 2)
  have hle := henergy.tsum_le_tsum
    (fun n => fractionalPowerEnergyTerm_le_graphEnergy
      hsigma1 a b n (hrel n)) hmajor
  rw [Summable.tsum_add (ha.mul_left 2) (hb.mul_left 2),
    ha.tsum_mul_left, hb.tsum_mul_left] at hle
  exact hle
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem paper3UxxPhysicalRep_continuousOn_slice
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    {T t : ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (paper3UxxPhysicalRep p u v t)
      (Set.Icc (0 : ℝ) 1) := by
  have hjoint := paper3UxxPhysicalRep_continuousOn_strictSlab
    hsol ht.1 le_rfl ht.2
  exact hjoint.comp
    (continuousOn_const.prodMk continuousOn_id)
    (fun x hx => ⟨⟨le_rfl, le_rfl⟩, hx⟩)
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.Paper2.IntervalChiNegH1EnergyIdentity
open Chemotaxis.Paper2.IntervalChiNegH1LiftDeriv2Transfer
open Chemotaxis.Paper2.IntervalChiNegH1ChemDivRepresentative
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {u v : ℝ → intervalDomainPoint → ℝ}
    {T s t sigma uStar B : ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hs : s ∈ Set.Ioo (0 : ℝ) T) (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hsigma1 : sigma ≤ 1) (hB : 0 ≤ B)
    (huBound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |intervalDomainLift (u s) x - intervalDomainLift (u t) x| ≤ B)
    (huxxBound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3UxxPhysicalRep p u v s x -
        paper3UxxPhysicalRep p u v t x| ≤ B) :
    ‖weightedCoeffToLp 1 sigma
          (intervalDomainPerturbationCosineCoeff uStar (u s))
          (intervalDomainX2SigmaPerturbation_of_classical_positive
            hsol hs hsigma1) -
        weightedCoeffToLp 1 sigma
          (intervalDomainPerturbationCosineCoeff uStar (u t))
          (intervalDomainX2SigmaPerturbation_of_classical_positive
            hsol ht hsigma1)‖ ≤ 4 * B := by
  let phi : ℝ → ℝ := fun x =>
    intervalDomainLift (u s) x - intervalDomainLift (u t) x
  let F : ℝ → ℝ := fun x =>
    paper3UxxPhysicalRep p u v s x - paper3UxxPhysicalRep p u v t x
  let a : ℕ → ℂ := fun n => ((cosineCoeffs phi n : ℝ) : ℂ)
  let b : ℕ → ℂ := fun n => ((cosineCoeffs F n : ℝ) : ℂ)
  have huS : ContinuousOn (intervalDomainLift (u s)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 s hs).1.1.continuousOn
  have huT : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
  have hphiCont : ContinuousOn phi (Set.Icc (0 : ℝ) 1) := by
    exact huS.sub huT
  have hFS : ContinuousOn (paper3UxxPhysicalRep p u v s)
      (Set.Icc (0 : ℝ) 1) := paper3UxxPhysicalRep_continuousOn_slice hsol hs
  have hFT : ContinuousOn (paper3UxxPhysicalRep p u v t)
      (Set.Icc (0 : ℝ) 1) := paper3UxxPhysicalRep_continuousOn_slice hsol ht
  have hFCont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
    exact hFS.sub hFT
  have hphiData := cosineCoeffs_l2_norm_le_of_pointwise_abs_bound hB
    (hphiCont.aestronglyMeasurable measurableSet_Icc)
    (by simpa [phi] using huBound)
  have hFData := cosineCoeffs_l2_norm_le_of_pointwise_abs_bound hB
    (hFCont.aestronglyMeasurable measurableSet_Icc)
    (by simpa [F] using huxxBound)
  have ha : Summable fun n => ‖a n‖ ^ 2 := by
    simpa [a, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hphiData.1
  have hb : Summable fun n => ‖b n‖ ^ 2 := by
    simpa [b, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hFData.1
  have hphiSInt : IntervalIntegrable
      (fun x => intervalDomainLift (u s) x - uStar) volume 0 1 := by
    exact (huS.sub continuousOn_const).intervalIntegrable_of_Icc (by norm_num)
  have hphiTInt : IntervalIntegrable
      (fun x => intervalDomainLift (u t) x - uStar) volume 0 1 := by
    exact (huT.sub continuousOn_const).intervalIntegrable_of_Icc (by norm_num)
  have hphiCoeff : ∀ n,
      a n = intervalDomainPerturbationCosineCoeff uStar (u s) n -
        intervalDomainPerturbationCosineCoeff uStar (u t) n := by
    intro n
    have hsub := cosineCoeffs_sub_of_intervalIntegrable n hphiSInt hphiTInt
    have hcongr : cosineCoeffs phi n =
        cosineCoeffs (fun x =>
          (intervalDomainLift (u s) x - uStar) -
            (intervalDomainLift (u t) x - uStar)) n := by
      exact paper3_cosineCoeffs_congr_on_Icc (fun x _hx => by ring) n
    dsimp [a]
    rw [hcongr, hsub]
    simp [intervalDomainPerturbationCosineCoeff]
  have hFSInt : IntervalIntegrable (paper3UxxPhysicalRep p u v s)
      volume 0 1 := hFS.intervalIntegrable_of_Icc (by norm_num)
  have hFTInt : IntervalIntegrable (paper3UxxPhysicalRep p u v t)
      volume 0 1 := hFT.intervalIntegrable_of_Icc (by norm_num)
  have hFCoeff : ∀ n, b n =
      ((cosineCoeffs (paper3UxxPhysicalRep p u v s) n : ℝ) : ℂ) -
        ((cosineCoeffs (paper3UxxPhysicalRep p u v t) n : ℝ) : ℂ) := by
    intro n
    have hsub := cosineCoeffs_sub_of_intervalIntegrable n hFSInt hFTInt
    dsimp [b, F]
    rw [hsub]
    push_cast
    rfl
  have hrel : ∀ n, b n =
      -((neumannEigenvalue 1 n : ℝ) : ℂ) * a n := by
    intro n
    rw [hFCoeff n,
      paper3UxxPhysicalRep_cosineCoeff_eq_graphCoeff
        (uStar := uStar) hsol hs n,
      paper3UxxPhysicalRep_cosineCoeff_eq_graphCoeff
        (uStar := uStar) hsol ht n,
      hphiCoeff n]
    ring
  have hmem := fractionalPowerEnergy_summable_of_graphCoeffs
    hsigma1 ha hb hrel
  have henergy := fractionalPowerEnergy_tsum_le_graphCoeffs
    hsigma1 ha hb hrel
  let A : ℝ := ∑' n, ‖a n‖ ^ 2
  let D : ℝ := ∑' n, ‖b n‖ ^ 2
  have hA0 : 0 ≤ A := tsum_nonneg fun n => sq_nonneg ‖a n‖
  have hD0 : 0 ≤ D := tsum_nonneg fun n => sq_nonneg ‖b n‖
  have hAroot : Real.sqrt A ≤ 2 * B := by
    simpa [A, a, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hphiData.2
  have hDroot : Real.sqrt D ≤ 2 * B := by
    simpa [D, b, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hFData.2
  have hAle : A ≤ 4 * B ^ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg A) hAroot
    have hsqrt := Real.sq_sqrt hA0
    nlinarith [hsqrt]
  have hDle : D ≤ 4 * B ^ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg D) hDroot
    have hsqrt := Real.sq_sqrt hD0
    nlinarith [hsqrt]
  have henergy16 : (∑' n, fractionalPowerEnergyTerm 1 sigma a n) ≤
      16 * B ^ 2 := by
    dsimp [A, D] at hAle hDle
    exact henergy.trans (by nlinarith)
  have hvec :
      weightedCoeffToLp 1 sigma
          (intervalDomainPerturbationCosineCoeff uStar (u s))
          (intervalDomainX2SigmaPerturbation_of_classical_positive
            hsol hs hsigma1) -
        weightedCoeffToLp 1 sigma
          (intervalDomainPerturbationCosineCoeff uStar (u t))
          (intervalDomainX2SigmaPerturbation_of_classical_positive
            hsol ht hsigma1) =
      weightedCoeffToLp 1 sigma a hmem := by
    ext n
    change
      (((1 + neumannEigenvalue 1 n) ^ sigma : ℝ) : ℂ) *
          intervalDomainPerturbationCosineCoeff uStar (u s) n -
        (((1 + neumannEigenvalue 1 n) ^ sigma : ℝ) : ℂ) *
          intervalDomainPerturbationCosineCoeff uStar (u t) n =
        (((1 + neumannEigenvalue 1 n) ^ sigma : ℝ) : ℂ) * a n
    rw [hphiCoeff n]
    ring
  rw [hvec, norm_weightedCoeffToLp]
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg (by norm_num) hB, ?_⟩
  nlinarith
