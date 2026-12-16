-- Prove2me | solution 1 for Chemotaxis.Paper2.intervalDomain_weightedSignal_gradient_preestimate
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:30:26.461989+00:00
-- url     : https://prove2.me/submissions/4935e62a-0552-4fc0-8e05-518ca76e5c28

import Definitions.hex_27.hex_4b.Def_Chemotaxis_PDE_Interval_MoserDxJointContinuity
import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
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
import Theorems.hex_5f.hex_34.Thm_Chemotaxis_Paper3_interval_elliptic_lower_bound_of_source_ge

set_option maxSynthPendingDepth 3

section
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms (contDiffOn_two_hasDerivAt_pair)
namespace Chemotaxis.Paper3
noncomputable section
 theorem lift_eq_interior_from_ce62e3b82b (f : intervalDomainPoint → ℝ)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainLift f y = f ⟨y, Set.Ioo_subset_Icc_self hy⟩ := by
  rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hy)]
theorem intervalDomain_classical_v_lower_of_u_lower_at_time
    {p : CM2Params} {T t deltaU : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hdelta : 0 < deltaU)
    (hu : ∀ x : intervalDomainPoint, deltaU ≤ u t x) :
    ∀ x : intervalDomainPoint, p.ν / p.μ * deltaU ^ p.γ ≤ v t x := by
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have hclosed := hreg.2.2.2.2.1 t ht
  obtain ⟨_hu_closed, hv_closed⟩ := hclosed
  obtain ⟨hv_c2, _hv_deriv0, _hv_deriv1⟩ := hv_closed
  have hneu := hreg.2.2.2.1 t ht
  obtain ⟨_hneu_u, hneu_v⟩ := hneu
  obtain ⟨hNeu0, hNeu1⟩ := hneu_v
  have hv_cont : ContinuousOn (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) :=
    hv_c2.continuousOn
  have hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (deriv (intervalDomainLift (v t))) y := by
    intro y hy
    exact
      ((contDiffOn_two_hasDerivAt_pair isOpen_Ioo
        (hv_c2.mono Set.Ioo_subset_Icc_self) hy).2).differentiableAt
  have hPDE_v : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (intervalDomainLift (v t))) y
        = p.μ * intervalDomainLift (v t) y
          - p.ν * (intervalDomainLift (u t) y) ^ p.γ := by
    intro y hy
    have hxy : (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint)
        ∈ intervalDomain.inside := hy
    have hpv := hsol.pde_v ht.1 ht.2 hxy
    rw [_root_.Chemotaxis.Paper3.lift_eq_interior_from_ce62e3b82b (v t) hy, _root_.Chemotaxis.Paper3.lift_eq_interior_from_ce62e3b82b (u t) hy]
    have hlap : intervalDomain.laplacian (v t)
        (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint)
        = deriv (deriv (intervalDomainLift (v t))) y := rfl
    rw [hlap] at hpv
    linarith [hpv]
  have hSrc : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      p.ν * deltaU ^ p.γ ≤ p.ν * (intervalDomainLift (u t) y) ^ p.γ := by
    intro y hy
    have hyu : deltaU ≤ intervalDomainLift (u t) y := by
      rw [_root_.Chemotaxis.Paper3.lift_eq_interior_from_ce62e3b82b (u t) hy]
      exact hu ⟨y, Set.Ioo_subset_Icc_self hy⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hdelta.le hyu p.hγ.le) p.hν.le
  have hlower := interval_elliptic_lower_bound_of_source_ge
    (V := intervalDomainLift (v t))
    (Src := fun y => p.ν * (intervalDomainLift (u t) y) ^ p.γ)
    (mu := p.μ) (c0 := p.ν * deltaU ^ p.γ)
    p.hμ hv_cont hd2 hPDE_v hSrc hNeu0 hNeu1
  intro x
  have hx := hlower x.1 x.2
  have hconst :
      (p.ν * deltaU ^ p.γ) / p.μ
        = p.ν / p.μ * deltaU ^ p.γ := by
    ring
  rw [hconst] at hx
  have hsimpa := hx
  simp only [intervalDomainLift, Subtype.coe_prop, ↓reduceDIte, ge_iff_le] at hsimpa ⊢; exact hsimpa
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalCosineCoeffDecay Chemotaxis.IntervalCosineInversion
open Chemotaxis.HeatKernelGradientEstimates Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE.ResolventEstimate Chemotaxis.CosineParsevalTransfer
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2 (IsPaper2ClassicalSolution)
/-- **Uniform positive lower bound for `lift (u τ)` on a closed time sub-interval
`[s,t] ⊂ (0,T)` jointly in time and space.**

For a positive classical solution and any `0 < s ≤ t < T`, there exists `δ > 0`
such that `δ ≤ intervalDomainLift (u τ) x` simultaneously for every `τ ∈ [s,t]`
and every `x ∈ [0,1]`.

Proof: conjunct (9) of the classical regularity bundle gives joint continuity of
`(τ,x) ↦ intervalDomainLift (u τ) x` on `Ioo 0 T ×ˢ Icc 0 1`; the compact closed
slab `Icc s t ×ˢ Icc 0 1` sits inside that open-by-closed slab, so the function
attains its minimum on the compact at some `(τ₀,x₀)`; closed-domain positivity
`u_pos'` (via `solution_lift_pos`) makes that minimum strictly positive. -/
theorem lift_u_uniformPositive_on_compact
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htT : t < T) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ τ ∈ Set.Icc s t, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        δ ≤ intervalDomainLift (u τ) x := by
  classical
  -- (9) joint continuity of `(τ,x) ↦ lift (u τ) x` on `Ioo 0 T ×ˢ Icc 0 1`.
  have hfield : ContinuousOn
      (Function.uncurry (fun (τ : ℝ) (x : ℝ) => intervalDomainLift (u τ) x))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.2.2).1
  -- compact slab `Icc s t ×ˢ Icc 0 1`.
  have hKcompact : IsCompact (Set.Icc s t ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hKne : (Set.Icc s t ×ˢ Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨(s, 0), ⟨Set.left_mem_Icc.mpr hst, by constructor <;> norm_num⟩⟩
  -- inclusion `Icc s t ×ˢ Icc 0 1 ⊆ Ioo 0 T ×ˢ Icc 0 1`.
  have hsub : Set.Icc s t ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨τ, x⟩ ⟨hτ, hx⟩
    refine ⟨⟨lt_of_lt_of_le hs hτ.1, lt_of_le_of_lt hτ.2 htT⟩, hx⟩
  -- restrict continuity to the compact slab.
  have hcontK : ContinuousOn
      (Function.uncurry (fun (τ : ℝ) (x : ℝ) => intervalDomainLift (u τ) x))
      (Set.Icc s t ×ˢ Set.Icc (0 : ℝ) 1) := hfield.mono hsub
  -- minimum of the (uncurried) continuous function on the nonempty compact.
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ :=
    hKcompact.exists_isMinOn hKne hcontK
  -- the minimum value is positive: `q₀ = (τ₀, x₀)` with `τ₀ ∈ Ioo 0 T`,
  -- `x₀ ∈ Icc 0 1`, so `solution_lift_pos` applies.
  obtain ⟨τ₀, x₀⟩ := q₀
  obtain ⟨hτ₀_mem, hx₀_mem⟩ := hq₀_mem
  have hτ₀_open : τ₀ ∈ Set.Ioo (0 : ℝ) T :=
    ⟨lt_of_lt_of_le hs hτ₀_mem.1, lt_of_le_of_lt hτ₀_mem.2 htT⟩
  have hmin_pos : 0 < intervalDomainLift (u τ₀) x₀ :=
    solution_lift_pos hsol hτ₀_open x₀ hx₀_mem
  refine ⟨intervalDomainLift (u τ₀) x₀, hmin_pos, ?_⟩
  intro τ hτ x hx
  have hmem : (τ, x) ∈ Set.Icc s t ×ˢ Set.Icc (0 : ℝ) 1 := ⟨hτ, hx⟩
  exact isMinOn_iff.mp hq₀_min (τ, x) hmem
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2
theorem intervalDomain_solution_lift_v_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (v t) x := by
  obtain ⟨δ, hδ, hδu⟩ :=
    lift_u_uniformPositive_on_compact hsol ht0 (le_refl t) htT
  have hvlow := Chemotaxis.Paper3.intervalDomain_classical_v_lower_of_u_lower_at_time
      (p := p) (T := T) (t := t) (u := u) (v := v) hsol ⟨ht0, htT⟩ hδ
      (fun X => by
        have heq : intervalDomainLift (u t) X.1 = u t X := by
          by_cases hxmem : X.1 ∈ Set.Icc (0 : ℝ) 1
          · simp [intervalDomainLift, hxmem]
          · exact (hxmem X.2).elim
        rw [← heq]
        exact hδu t ⟨le_rfl, le_rfl⟩ X.1 X.2)
  intro x hx
  have hconst : 0 < p.ν / p.μ * δ ^ p.γ :=
    mul_pos (div_pos p.hν p.hμ) (Real.rpow_pos_of_pos hδ _)
  have hxlow := hvlow (⟨x, hx⟩ : intervalDomain.Point)
  have hlift : intervalDomainLift (v t) x = v t (⟨x, hx⟩ : intervalDomain.Point) := by
    simp [intervalDomainLift, hx]
  rw [hlift]
  exact hconst.trans_le hxlow
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2
/-- Positivity of the derivative of the elliptic multiplier
`V^P (1+V)^(-β)`, with the sharp factor `P-β`. -/
lemma weightedSignalMultiplier_deriv_lower
    {P beta V D : ℝ} (hbeta : 0 ≤ beta)
    (hV : 0 ≤ V) :
    (P - beta) * (V ^ (P - 1) * (1 + V) ^ (-beta) * D ^ 2) ≤
      V ^ (P - 1) * (1 + V) ^ (-beta - 1) *
        (P + (P - beta) * V) * D ^ 2 := by
  have hbase : 0 < 1 + V := by linarith
  have hpowV : 0 ≤ V ^ (P - 1) := Real.rpow_nonneg hV _
  have hpowBase : 0 ≤ (1 + V) ^ (-beta - 1) :=
    Real.rpow_nonneg hbase.le _
  have hD : 0 ≤ D ^ 2 := sq_nonneg D
  have hrel : (1 + V) ^ (-beta) =
      (1 + V) ^ (-beta - 1) * (1 + V) := by
    calc
      (1 + V) ^ (-beta) = (1 + V) ^ ((-beta - 1) + 1) := by ring_nf
      _ = (1 + V) ^ (-beta - 1) * (1 + V) ^ (1 : ℝ) :=
        Real.rpow_add hbase _ _
      _ = (1 + V) ^ (-beta - 1) * (1 + V) := by rw [Real.rpow_one]
  rw [hrel]
  let H := V ^ (P - 1) * (1 + V) ^ (-beta - 1) * D ^ 2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hcoef : (P - beta) * (1 + V) ≤ P + (P - beta) * V := by
    nlinarith
  calc
    (P - beta) *
        (V ^ (P - 1) * ((1 + V) ^ (-beta - 1) * (1 + V)) * D ^ 2) =
      ((P - beta) * (1 + V)) * H := by ring
    _ ≤ (P + (P - beta) * V) * H :=
      mul_le_mul_of_nonneg_right hcoef hH
    _ = V ^ (P - 1) * (1 + V) ^ (-beta - 1) *
        (P + (P - beta) * V) * D ^ 2 := by ring
end Chemotaxis.Paper2
end
end

open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis

theorem solution
    {p : CM2Params} {T t P : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    (P - p.β) *
        (∫ x in (0 : ℝ)..1,
          intervalDomainLift (v t) x ^ (P - 1) *
            (1 + intervalDomainLift (v t) x) ^ (-p.β) *
              deriv (intervalDomainLift (v t)) x ^ 2) +
      p.μ * (∫ x in (0 : ℝ)..1,
        intervalDomainLift (v t) x ^ (P + 1) *
          (1 + intervalDomainLift (v t) x) ^ (-p.β)) ≤
    p.ν * (∫ x in (0 : ℝ)..1,
      intervalDomainLift (u t) x ^ p.γ *
        intervalDomainLift (v t) x ^ P *
          (1 + intervalDomainLift (v t) x) ^ (-p.β)) := by
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let W : ℝ → ℝ := fun x => V x ^ P * (1 + V x) ^ (-p.β)
  let W' : ℝ → ℝ := fun x =>
    V x ^ (P - 1) * (1 + V x) ^ (-p.β - 1) *
      (P + (P - p.β) * V x) * deriv V x
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV2 : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hVpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < V x := by
    simpa [V] using intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT
  have hUpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < U x := by
    intro x hx
    simpa [U] using solution_lift_pos hsol ht x hx
  have hdVcont : ContinuousOn (deriv V) (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using
      (resolverGradReal_contDiffOn_Icc hsol ht).continuousOn.congr
        (fun x hx => solution_lift_v_deriv_eq_resolverGrad_Icc hsol ht hx)
  have hbase_ne : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ((fun _ : ℝ => (1 : ℝ)) + V) x ≠ 0 := by
    intro x hx
    simpa only [Pi.add_apply] using
      ne_of_gt (show 0 < 1 + V x by linarith [hVpos x hx])
  have hWcont : ContinuousOn W (Set.Icc (0 : ℝ) 1) := by
    exact (hV2.continuousOn.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hVpos x hx)))).mul
        ((continuousOn_const.add hV2.continuousOn).rpow_const
          (fun x hx => Or.inl (hbase_ne x hx)))
  have hW'cont : ContinuousOn W' (Set.Icc (0 : ℝ) 1) := by
    exact ((((hV2.continuousOn.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hVpos x hx)))).mul
        ((continuousOn_const.add hV2.continuousOn).rpow_const
          (fun x hx => Or.inl (hbase_ne x hx)))).mul
            (continuousOn_const.add
              (continuousOn_const.mul hV2.continuousOn))).mul hdVcont)
  have hWderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt W (W' x) x := by
    intro x hx
    have hxIcc := Set.Ioo_subset_Icc_self hx
    have hVderiv :=
      (Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
        isOpen_Ioo (hV2.mono Set.Ioo_subset_Icc_self) hx).1
    have hbaseDeriv : HasDerivAt (fun y => 1 + V y) (deriv V x) x :=
      hVderiv.const_add 1
    have hraw := (hVderiv.rpow_const (p := P)
      (Or.inl (ne_of_gt (hVpos x hxIcc)))).mul
        (hbaseDeriv.rpow_const (p := -p.β)
          (Or.inl (ne_of_gt (by linarith [hVpos x hxIcc]))))
    have hVpow : V x ^ P = V x ^ (P - 1) * V x := by
      calc
        V x ^ P = V x ^ ((P - 1) + 1) := by ring_nf
        _ = V x ^ (P - 1) * V x ^ (1 : ℝ) :=
          Real.rpow_add (hVpos x hxIcc) _ _
        _ = V x ^ (P - 1) * V x := by rw [Real.rpow_one]
    have hBpow : (1 + V x) ^ (-p.β) =
        (1 + V x) ^ (-p.β - 1) * (1 + V x) := by
      calc
        (1 + V x) ^ (-p.β) = (1 + V x) ^ ((-p.β - 1) + 1) := by ring_nf
        _ = (1 + V x) ^ (-p.β - 1) * (1 + V x) ^ (1 : ℝ) :=
          Real.rpow_add (by linarith [hVpos x hxIcc]) _ _
        _ = (1 + V x) ^ (-p.β - 1) * (1 + V x) := by rw [Real.rpow_one]
    have hrawW : HasDerivAt W
        (deriv V x * P * V x ^ (P - 1) * (1 + V x) ^ (-p.β) +
          V x ^ P * (deriv V x * -p.β *
            (1 + V x) ^ (-p.β - 1))) x := by
      have hsimpa := hraw
      simp only [mul_neg, neg_mul, W] at hsimpa ⊢; exact hsimpa
    exact hrawW.congr_deriv (by
      dsimp [W']
      rw [hVpow, hBpow]
      ring)
  have hV2deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (deriv V) (deriv (deriv V) x) x := by
    intro x hx
    exact (Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
      isOpen_Ioo (hV2.mono Set.Ioo_subset_Icc_self) hx).2
  have hW'int : IntervalIntegrable W' volume 0 1 := by
    have hc : ContinuousOn W' (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hW'cont
    exact hc.intervalIntegrable
  have hV2int : IntervalIntegrable (deriv (deriv V)) volume 0 1 :=
    intervalIntegrable_deriv_deriv_of_contDiffOn_two hV2
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (u := W) (v := deriv V)
    (u' := W') (v' := deriv (deriv V))
    (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hWcont)
    (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hdVcont)
    (by simpa using hWderiv) (by simpa using hV2deriv) hW'int hV2int
  have hNeu0 : deriv V 0 = 0 := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.2.1
  have hNeu1 : deriv V 1 = 0 := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.2.2
  have hgradlower :
      (P - p.β) * (∫ x in (0 : ℝ)..1,
        V x ^ (P - 1) * (1 + V x) ^ (-p.β) * deriv V x ^ 2) ≤
        ∫ x in (0 : ℝ)..1, W' x * deriv V x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num)
    · have hc : ContinuousOn
          (fun x => (P - p.β) *
            (V x ^ (P - 1) * (1 + V x) ^ (-p.β) * deriv V x ^ 2))
          (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact ((((hV2.continuousOn.rpow_const
            (fun x hx => Or.inl (ne_of_gt (hVpos x hx)))).mul
          ((continuousOn_const.add hV2.continuousOn).rpow_const
            (fun x hx => Or.inl (hbase_ne x hx)))).mul
              (hdVcont.pow 2)).const_mul (P - p.β))
      exact hc.intervalIntegrable
    · have hc : ContinuousOn (fun x => W' x * deriv V x)
          (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact hW'cont.mul hdVcont
      exact hc.intervalIntegrable
    · intro x hx
      dsimp [W']
      simpa [mul_assoc, pow_two] using weightedSignalMultiplier_deriv_lower
        (P := P) (beta := p.β) (V := V x) (D := deriv V x)
        p.hβ (hVpos x hx).le
  have hlap_upper :
      (∫ x in (0 : ℝ)..1, W x * deriv (deriv V) x) ≤
        -(P - p.β) * (∫ x in (0 : ℝ)..1,
          V x ^ (P - 1) * (1 + V x) ^ (-p.β) * deriv V x ^ 2) := by
    rw [hIBP, hNeu0, hNeu1]
    linarith
  have hPDE :
      (∫ x in (0 : ℝ)..1, W x * deriv (deriv V) x) =
        ∫ x in (0 : ℝ)..1,
          p.μ * (V x ^ (P + 1) * (1 + V x) ^ (-p.β)) -
            p.ν * (U x ^ p.γ * V x ^ P * (1 + V x) ^ (-p.β)) := by
    apply intervalIntegral.integral_congr_ae
    rw [Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := by simp
    refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    push Not at hx
    obtain ⟨hxIoc, hne⟩ := hx
    simp only [Set.mem_singleton_iff]
    by_contra hx1
    have hxoo : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hx1⟩
    apply hne
    have hpde : deriv (deriv V) x = p.μ * V x - p.ν * U x ^ p.γ := by
      simpa [V, U] using
        intervalDomain_v_xx_eq_reaction_lift hsol ht0 htT hxoo.1 hxoo.2
    have hVpow : V x ^ P * V x = V x ^ (P + 1) := by
      calc
        V x ^ P * V x = V x ^ P * V x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = V x ^ (P + 1) :=
          (Real.rpow_add (hVpos x (Set.Ioo_subset_Icc_self hxoo)) _ _).symm
    dsimp [W]
    rw [hpde]
    rw [← hVpow]
    ring
  rw [hPDE] at hlap_upper
  have hVtermInt : IntervalIntegrable
      (fun x => V x ^ (P + 1) * (1 + V x) ^ (-p.β)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (hV2.continuousOn.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hVpos x hx)))).mul
        ((continuousOn_const.add hV2.continuousOn).rpow_const
          (fun x hx => Or.inl (hbase_ne x hx)))
  have hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
  have hCrossInt : IntervalIntegrable
      (fun x => U x ^ p.γ * V x ^ P * (1 + V x) ^ (-p.β)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((hUcont.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul
        (hV2.continuousOn.rpow_const
          (fun x hx => Or.inl (ne_of_gt (hVpos x hx))))).mul
            ((continuousOn_const.add hV2.continuousOn).rpow_const
              (fun x hx => Or.inl (hbase_ne x hx)))
  rw [intervalIntegral.integral_sub (hVtermInt.const_mul p.μ)
      (hCrossInt.const_mul p.ν),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hlap_upper
  dsimp [V, U] at hlap_upper ⊢
  linarith
