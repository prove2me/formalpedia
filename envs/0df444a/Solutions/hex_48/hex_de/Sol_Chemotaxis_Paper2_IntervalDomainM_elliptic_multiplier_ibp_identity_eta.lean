-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainM.elliptic_multiplier_ibp_identity_eta
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:17:14.476519+00:00
-- url     : https://prove2.me/submissions/c06aa6dd-7b08-4bb5-84e2-9d4c20ddf1c3

import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_ff.hex_b9.Def_Chemotaxis_Paper2_IntervalDomainMFiniteDescent
import Definitions.hex_43.hex_08.Def_Chemotaxis_Paper2_IntervalDomainMFlux
import Definitions.hex_5e.hex_4a.Def_Chemotaxis_Paper2_IntervalDomainMWeightedGradient
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2 (IsPaper2ClassicalSolution)
/-- **Open-interior flux integration-by-parts** (the chemotaxis cousin of
`intervalEnergyByParts_open`).  Requires only continuity of `φ, F` on `[0,1]`,
interior `HasDerivAt`, integrability, and the flux endpoint vanishing
`F 0 = F 1 = 0`.  `∫₀¹ φ·F' = − ∫₀¹ φ'·F`. -/
theorem intervalFluxByParts_open
    {φ φ' F F' : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.uIcc (0 : ℝ) 1))
    (hF_cont : ContinuousOn F (Set.uIcc (0 : ℝ) 1))
    (hφ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hF : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' x) x)
    (hφ'int : IntervalIntegrable φ' MeasureTheory.volume 0 1)
    (hF'int : IntervalIntegrable F' MeasureTheory.volume 0 1)
    (hbc0 : F 0 = 0) (hbc1 : F 1 = 0) :
    (∫ x in (0 : ℝ)..1, φ x * F' x) = - ∫ x in (0 : ℝ)..1, φ' x * F x := by
  classical
  have hmm : Set.Ioo (min (0:ℝ) 1) (max 0 1) = Set.Ioo (0:ℝ) 1 := by
    rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1), max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  have hφ_io : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt φ (φ' x) x := by
    rw [hmm]; exact hφ
  have hF_io : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt F (F' x) x := by
    rw [hmm]; exact hF
  have hIBP :
      (∫ x in (0:ℝ)..1, φ x * F' x) =
        φ 1 * F 1 - φ 0 * F 0 - ∫ x in (0:ℝ)..1, φ' x * F x :=
    integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hφ_cont hF_cont hφ_io hF_io hφ'int hF'int
  rw [hIBP, hbc0, hbc1]; ring
end
end Chemotaxis.Paper2
end

section
open MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalFullKernelRegularity
/-- Continuity of `deriv (lift f)` on the closed `[0,1]` from closed-`C²` and the
genuine endpoint Neumann values `derivWithin (lift f) [0,1] {0,1} = 0`. -/
theorem deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    {f : intervalDomainPoint → ℝ}
    (hf : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
    (hdw0 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 0 = 0)
    (hdw1 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 1 = 0) :
    ContinuousOn (deriv (intervalDomainLift f)) (Set.Icc (0:ℝ) 1) := by
  refine (continuousOn_derivWithin_of_contDiffOn_two hf).congr ?_
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rw [← hx0, deriv_intervalDomainLift_eq_zero_at_zero, hdw0]
  · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · rw [hx1, deriv_intervalDomainLift_eq_zero_at_one, hdw1]
    · exact deriv_eq_derivWithin_interior ⟨hx0, hx1⟩
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem solution_lift_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  exact (u_pos hsol ht.1 ht.2 ⟨x, hx⟩).trans_eq
    (intervalDomainLift_apply_of_mem (u t) hx).symm
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
theorem deriv_v_continuousOn_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn (deriv (intervalDomainLift (v t))) (Set.Icc (0 : ℝ) 1) := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2
  have hdw0 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    let X0 : intervalDomain.Point := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    have hbd : X0 ∈ intervalDomainM.boundary := Or.inl rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Ici (0 : ℝ)) 0 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X0] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (0 : ℝ)] Set.Ici 0 := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, le_of_lt hy⟩
    rwa [derivWithin_congr_set hsets]
  have hdw1 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 1 = 0 := by
    let X1 : intervalDomain.Point := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    have hbd : X1 ∈ intervalDomainM.boundary := Or.inr rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Iic (1 : ℝ)) 1 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X1] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (1 : ℝ)] Set.Iic 1 := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨le_of_lt hy, h⟩
    rwa [derivWithin_congr_set hsets]
  exact deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    hV.1 hdw0 hdw1
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
theorem elliptic_multiplier_hasDerivAt_eta
    {p : CM2Params} {T t r eta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let U := intervalDomainLift (u t)
    let V := intervalDomainLift (v t)
    let H := fun y => U y ^ r * (1 + V y) ^ (-eta)
    HasDerivAt H
      (r * U x ^ (r - 1) * deriv U x * (1 + V x) ^ (-eta) -
        eta * U x ^ r * deriv V x *
          (1 + V x) ^ (-(eta + 1))) x := by
  dsimp
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hU2 := (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hV2 := (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hU : HasDerivAt (intervalDomainLift (u t))
      (deriv (intervalDomainLift (u t)) x) x :=
    (Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
    isOpen_Ioo (hU2.mono Set.Ioo_subset_Icc_self) hx).1
  have hV : HasDerivAt (intervalDomainLift (v t))
      (deriv (intervalDomainLift (v t)) x) x :=
    (Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
    isOpen_Ioo (hV2.mono Set.Ioo_subset_Icc_self) hx).1
  have hUx : 0 < intervalDomainLift (u t) x :=
    solution_lift_pos_Icc hsol ht x (Set.Ioo_subset_Icc_self hx)
  have hBx : 0 < 1 + intervalDomainLift (v t) x := by
    have := hsol.v_nonneg (x :=
      (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomain.Point)) ht0 htT
    have hlift : intervalDomainLift (v t) x =
        v t (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomain.Point) := by
      simp [intervalDomainLift, Set.Ioo_subset_Icc_self hx]
    rw [hlift]
    linarith
  have hUr := hU.rpow_const (p := r) (Or.inl (ne_of_gt hUx))
  have hB : HasDerivAt (fun y => 1 + intervalDomainLift (v t) y)
      (deriv (intervalDomainLift (v t)) x) x := by
    refine ((hasDerivAt_const x (1 : ℝ)).add hV).congr_deriv ?_
    simp
  have hBpow := hB.rpow_const (p := -eta) (Or.inl (ne_of_gt hBx))
  refine (hUr.mul hBpow).congr_deriv ?_
  ring_nf
end Chemotaxis.Paper2.IntervalDomainM
end
end

open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainM

theorem solution
    {p : CM2Params} {T t r eta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    let U := intervalDomainLift (u t)
    let V := intervalDomainLift (v t)
    let Signed := ∫ x in (0 : ℝ)..1,
      U x ^ (r - 1) * deriv U x * deriv V x * (1 + V x) ^ (-eta)
    eta * descentVGradient r (eta + 1) u v t =
      r * Signed +
        p.μ * (∫ x in (0 : ℝ)..1,
          U x ^ r * V x * (1 + V x) ^ (-eta)) -
        p.ν * (∫ x in (0 : ℝ)..1,
          U x ^ (r + p.γ) * (1 + V x) ^ (-eta)) := by
  dsimp only
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let H : ℝ → ℝ := fun x => U x ^ r * (1 + V x) ^ (-eta)
  let H' : ℝ → ℝ := fun x =>
    r * U x ^ (r - 1) * deriv U x * (1 + V x) ^ (-eta) -
      eta * U x ^ r * deriv V x * (1 + V x) ^ (-(eta + 1))
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hU2 : ContDiffOn ℝ 2 U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hV2 : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hdVcont : ContinuousOn (deriv V) (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using deriv_v_continuousOn_Icc hsol ht0 htT
  have hUpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < U x := by
    intro x hx
    simpa [U] using solution_lift_pos_Icc hsol ht x hx
  have hVnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x := by
    intro x hx
    simpa [V, intervalDomainLift, hx] using
      hsol.v_nonneg (x := (⟨x, hx⟩ : intervalDomain.Point)) ht0 htT
  have hHcont : ContinuousOn H (Set.Icc (0 : ℝ) 1) := by
    have hbase : ContinuousOn (fun x => 1 + V x) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.add hV2.continuousOn
    exact (hU2.continuousOn.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul
      (hbase.rpow_const (fun x hx => Or.inl
        (ne_of_gt (show 0 < 1 + V x by linarith [hVnonneg x hx]))))
  have hH'cont : ContinuousOn H' (Set.Icc (0 : ℝ) 1) := by
    have hdUcont : ContinuousOn (deriv U) (Set.Icc (0 : ℝ) 1) := by
      simpa [U] using (deriv_lift_contDiffOn_one_Icc hU2
        (derivWithin_left_zero hsol ht0 htT u (Or.inl rfl))
        (derivWithin_right_zero hsol ht0 htT u (Or.inl rfl))).continuousOn
    have hbase : ContinuousOn (fun x => 1 + V x) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.add hV2.continuousOn
    have hUr1 : ContinuousOn (fun x => U x ^ (r - 1)) (Set.Icc (0 : ℝ) 1) :=
      hU2.continuousOn.rpow_const
        (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))
    have hUr : ContinuousOn (fun x => U x ^ r) (Set.Icc (0 : ℝ) 1) :=
      hU2.continuousOn.rpow_const
        (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))
    have hB1 : ContinuousOn (fun x => (1 + V x) ^ (-eta))
        (Set.Icc (0 : ℝ) 1) :=
      hbase.rpow_const (fun x hx => Or.inl
        (ne_of_gt (show 0 < 1 + V x by linarith [hVnonneg x hx])))
    have hB2 : ContinuousOn (fun x => (1 + V x) ^ (-(eta + 1)))
        (Set.Icc (0 : ℝ) 1) :=
      hbase.rpow_const (fun x hx => Or.inl
        (ne_of_gt (show 0 < 1 + V x by linarith [hVnonneg x hx])))
    have hterm1 : ContinuousOn
        (fun x => r * U x ^ (r - 1) * deriv U x * (1 + V x) ^ (-eta))
        (Set.Icc (0 : ℝ) 1) :=
      ((continuousOn_const.mul hUr1).mul hdUcont).mul hB1
    have hterm2 : ContinuousOn
        (fun x => eta * U x ^ r * deriv V x * (1 + V x) ^ (-(eta + 1)))
        (Set.Icc (0 : ℝ) 1) :=
      ((continuousOn_const.mul hUr).mul hdVcont).mul hB2
    exact hterm1.sub hterm2
  have hHderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt H (H' x) x := by
    intro x hx
    simpa [U, V, H, H'] using
      elliptic_multiplier_hasDerivAt_eta hsol ht0 htT hx
  have hVderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (deriv V) (deriv (deriv V) x) x := by
    intro x hx
    exact (Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
      isOpen_Ioo (hV2.mono Set.Ioo_subset_Icc_self) hx).2
  have hH'int : IntervalIntegrable H' volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le zero_le_one] using hH'cont
  have hV2int : IntervalIntegrable (deriv (deriv V)) volume 0 1 :=
    intervalIntegrable_deriv_deriv_of_contDiffOn_two hV2
  have hNeu0 : deriv V 0 = 0 := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.2.1
  have hNeu1 : deriv V 1 = 0 := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.2.2
  have hIBP : (∫ x in (0 : ℝ)..1, H x * deriv (deriv V) x) =
      -∫ x in (0 : ℝ)..1, H' x * deriv V x :=
    intervalFluxByParts_open
      (by simpa [Set.uIcc_of_le zero_le_one] using hHcont)
      (by simpa [Set.uIcc_of_le zero_le_one] using hdVcont)
      hHderiv hVderiv hH'int hV2int hNeu0 hNeu1
  have hBneg : ContinuousOn (fun x => (1 + V x) ^ (-eta))
      (Set.Icc (0 : ℝ) 1) := by
    have hbase : ContinuousOn (fun x => 1 + V x) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.add hV2.continuousOn
    exact hbase.rpow_const (fun x hx => Or.inl
      (ne_of_gt (show 0 < 1 + V x by linarith [hVnonneg x hx])))
  have hBneg1 : ContinuousOn (fun x => (1 + V x) ^ (-(eta + 1)))
      (Set.Icc (0 : ℝ) 1) := by
    have hbase : ContinuousOn (fun x => 1 + V x) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.add hV2.continuousOn
    exact hbase.rpow_const (fun x hx => Or.inl
      (ne_of_gt (show 0 < 1 + V x by linarith [hVnonneg x hx])))
  have hUr : ContinuousOn (fun x => U x ^ r) (Set.Icc (0 : ℝ) 1) :=
    hU2.continuousOn.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))
  have hUr1 : ContinuousOn (fun x => U x ^ (r - 1)) (Set.Icc (0 : ℝ) 1) :=
    hU2.continuousOn.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))
  have hUrg : ContinuousOn (fun x => U x ^ (r + p.γ))
      (Set.Icc (0 : ℝ) 1) :=
    hU2.continuousOn.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))
  have hdUcont : ContinuousOn (deriv U) (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using (deriv_lift_contDiffOn_one_Icc hU2
      (derivWithin_left_zero hsol ht0 htT u (Or.inl rfl))
      (derivWithin_right_zero hsol ht0 htT u (Or.inl rfl))).continuousOn
  let A : ℝ → ℝ := fun x => U x ^ r * V x * (1 + V x) ^ (-eta)
  let B : ℝ → ℝ := fun x => U x ^ (r + p.γ) * (1 + V x) ^ (-eta)
  let S : ℝ → ℝ := fun x =>
    U x ^ (r - 1) * deriv U x * deriv V x * (1 + V x) ^ (-eta)
  let J : ℝ → ℝ := fun x =>
    U x ^ r * |deriv V x| ^ 2 * (1 + V x) ^ (-(eta + 1))
  have hAint : IntervalIntegrable A volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact (hUr.mul hV2.continuousOn).mul hBneg
  have hBint : IntervalIntegrable B volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hUrg.mul hBneg
  have hSint : IntervalIntegrable S volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact (((hUr1.mul hdUcont).mul hdVcont).mul hBneg)
  have hJint : IntervalIntegrable J volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact ((hUr.mul (hdVcont.abs.pow 2)).mul hBneg1)
  have hleftEq :
      (∫ x in (0 : ℝ)..1, H x * deriv (deriv V) x) =
        p.μ * (∫ x in (0 : ℝ)..1, A x) -
          p.ν * (∫ x in (0 : ℝ)..1, B x) := by
    have hpoint : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        H x * deriv (deriv V) x = p.μ * A x - p.ν * B x := by
      intro x hx
      have hpde : deriv (deriv V) x = p.μ * V x - p.ν * U x ^ p.γ := by
        simpa [U, V] using v_xx_eq_reaction_lift hsol ht0 htT hx.1 hx.2
      have hpow : U x ^ r * U x ^ p.γ = U x ^ (r + p.γ) := by
        rw [← Real.rpow_add (hUpos x (Set.Ioo_subset_Icc_self hx))]
      dsimp [H, A, B]
      rw [hpde]
      calc
        U x ^ r * (1 + V x) ^ (-eta) *
            (p.μ * V x - p.ν * U x ^ p.γ) =
          p.μ * (U x ^ r * V x * (1 + V x) ^ (-eta)) -
            p.ν * ((U x ^ r * U x ^ p.γ) * (1 + V x) ^ (-eta)) := by ring
        _ = p.μ * (U x ^ r * V x * (1 + V x) ^ (-eta)) -
            p.ν * (U x ^ (r + p.γ) * (1 + V x) ^ (-eta)) := by rw [hpow]
    calc
      _ = ∫ x in (0 : ℝ)..1, p.μ * A x - p.ν * B x := by
        apply intervalIntegral.integral_congr_ae
        have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by
          have heq : {x : ℝ | ¬ x ≠ 1} = ({1} : Set ℝ) := by ext x; simp
          rw [MeasureTheory.ae_iff, heq]
          exact Real.volume_singleton
        filter_upwards [hne1] with x hxne hxmem
        rw [Set.uIoc_of_le zero_le_one] at hxmem
        exact hpoint x ⟨hxmem.1, lt_of_le_of_ne hxmem.2 hxne⟩
      _ = _ := by
        rw [intervalIntegral.integral_sub (hAint.const_mul p.μ)
            (hBint.const_mul p.ν),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
  have hrightEq :
      (∫ x in (0 : ℝ)..1, H' x * deriv V x) =
        r * (∫ x in (0 : ℝ)..1, S x) -
          eta * (∫ x in (0 : ℝ)..1, J x) := by
    calc
      _ = ∫ x in (0 : ℝ)..1, r * S x - eta * J x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le zero_le_one] at hx
        dsimp [H', S, J]
        rw [sq_abs]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub (hSint.const_mul r)
            (hJint.const_mul eta),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
  rw [hleftEq, hrightEq] at hIBP
  change eta * (∫ x in (0 : ℝ)..1, J x) =
    r * (∫ x in (0 : ℝ)..1, S x) +
      p.μ * (∫ x in (0 : ℝ)..1, A x) -
      p.ν * (∫ x in (0 : ℝ)..1, B x)
  linarith
