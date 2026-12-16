-- Prove2me | solution 1 for Chemotaxis.Paper2.intervalDomain_Proposition_2_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:19:09.870998+00:00
-- url     : https://prove2.me/submissions/184860d2-7ed8-4d3d-a70c-07ab3248e45a

import Definitions.hex_a2.hex_ac.Def_Chemotaxis_PDE_Interval_IntervalFullKernelBoundaryRegularity
import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_04.hex_02.Def_Chemotaxis_Paper2_IntervalDomainL2UEnergyCombine
import Definitions.hex_2c.hex_36.Def_Chemotaxis_Paper2_IntervalDomainProposition23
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
import Theorems.hex_ad.hex_1d.Thm_Chemotaxis_IntervalDomainExistence_IntervalAgmonInterpolation_unitIntervalPositiveAgmonInterpolation
import Theorems.hex_ac.hex_53.Thm_Chemotaxis_Paper2_intervalDomain_weightedSignal_gradient_bound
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
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
/-- Strict positivity of the zero-extension on the closed physical interval. -/
theorem intervalDomainLift_pos_on_Icc
    {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift f y := by
  intro y hy
  simpa [intervalDomainLift, hy] using hf_pos ⟨y, hy⟩
/-- Nonvanishing form of `intervalDomainLift_pos_on_Icc`, for real-power APIs. -/
theorem intervalDomainLift_ne_on_Icc
    {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift f y ≠ 0 := by
  intro y hy
  exact ne_of_gt (intervalDomainLift_pos_on_Icc hf_pos y hy)
/-- Squared chain-rule factor for `d(a^(q/2))`. -/
theorem rpow_half_deriv_sq_factor {a b q : ℝ} (ha : 0 ≤ a) :
    ((q / 2) * a ^ (q / 2 - 1) * b) ^ 2 =
      (q ^ 2 / 4) * (a ^ (q - 2) * b ^ 2) := by
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast ha (q / 2 - 1) 2]
  ring_nf
/-- Integrability of the `g'²` term for
`g = (intervalDomainLift f)^(q/2)`, using the ordinary derivative representative
on the open interval. -/
theorem intervalDomainLift_rpow_deriv_sq_intervalIntegrable
    {q : ℝ} {f : intervalDomain.Point → ℝ}
    (hf_pos : ∀ x, 0 < f x)
    (hfC2 : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable
      (fun y =>
        ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
          deriv (intervalDomainLift f) y) ^ 2)
      volume (0 : ℝ) 1 := by
  set raw : ℝ → ℝ := fun y =>
    ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
      deriv (intervalDomainLift f) y) ^ 2
  set rep : ℝ → ℝ := fun y =>
    ((q / 2) * (intervalDomainLift f y) ^ (q / 2 - 1) *
      derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) y) ^ 2
  have hrep_cont : ContinuousOn rep (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hpow : ContinuousOn
        (fun y => (intervalDomainLift f y) ^ (q / 2 - 1)) (Set.Icc (0 : ℝ) 1) :=
      hfC2.continuousOn.rpow_const
        (fun y hy => Or.inl (intervalDomainLift_ne_on_Icc hf_pos y hy))
    have hdw : ContinuousOn
        (derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
        (Set.Icc (0 : ℝ) 1) :=
      continuousOn_derivWithin_of_contDiffOn_two hfC2
    exact (((continuousOn_const.mul hpow).mul hdw).pow 2)
  have hrep_int : IntervalIntegrable rep volume 0 1 := hrep_cont.intervalIntegrable
  change IntervalIntegrable raw volume (0 : ℝ) 1
  refine hrep_int.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := by simp
  refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  push Not at hy
  obtain ⟨hyIoc, hne⟩ := hy
  simp only [Set.mem_singleton_iff]
  by_contra hy1
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩
  apply hne
  have hderiv_eq :
      derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) y =
        deriv (intervalDomainLift f) y :=
    (deriv_eq_derivWithin_interior hyIoo).symm
  simp only [raw, rep, hderiv_eq]
end Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
end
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
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
noncomputable section
namespace Chemotaxis.Paper2
lemma intervalWeightedSignalTransform_lift_eq
    {P beta : ℝ} {f : intervalDomain.Point → ℝ}
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    intervalDomainLift (intervalWeightedSignalTransform P beta f) x =
      intervalDomainLift f x *
        (1 + intervalDomainLift f x) ^ (-(beta / (P + 1))) := by
  simp [intervalWeightedSignalTransform, intervalDomainLift, hx]
/-- The signal transform stays strictly positive on a positive signal. -/
lemma intervalWeightedSignalTransform_pos
    {P beta : ℝ} {f : intervalDomain.Point → ℝ}
    (hf : ∀ X, 0 < f X) :
    ∀ X, 0 < intervalWeightedSignalTransform P beta f X := by
  intro X
  exact mul_pos (hf X) (Real.rpow_pos_of_pos (by linarith [hf X]) _)
/-- Closed `C²` regularity of the transformed chemical slice. -/
lemma intervalWeightedSignalTransform_contDiffOn_two
    {p : CM2Params} {T t P beta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContDiffOn ℝ 2
      (intervalDomainLift (intervalWeightedSignalTransform P beta (v t)))
      (Set.Icc (0 : ℝ) 1) := by
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV2 : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hbase : ContDiffOn ℝ 2 (fun x => 1 + V x) (Set.Icc (0 : ℝ) 1) :=
    contDiffOn_const.add hV2
  have hbase_ne : ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 + V x ≠ 0 := by
    intro x hx
    exact ne_of_gt (by
      linarith [intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT x hx])
  have hcalc : ContDiffOn ℝ 2
      (fun x => V x * (1 + V x) ^ (-(beta / (P + 1))))
      (Set.Icc (0 : ℝ) 1) :=
    hV2.mul (hbase.rpow_const_of_ne hbase_ne)
  exact hcalc.congr fun x hx => by
    simpa [V] using
      intervalWeightedSignalTransform_lift_eq (P := P) (beta := beta)
        (f := v t) hx
/-- Scalar factor in the derivative of the weighted signal transform. -/
lemma weightedSignalTransform_deriv_factor_mem_unit
    {P beta V : ℝ} (hbeta : 0 ≤ beta) (hbetaP : beta < P)
    (hV : 0 ≤ V) :
    0 ≤ 1 - (beta / (P + 1)) * (V / (1 + V)) ∧
      1 - (beta / (P + 1)) * (V / (1 + V)) ≤ 1 := by
  have hP1 : 0 < P + 1 := by linarith
  have hc0 : 0 ≤ beta / (P + 1) := div_nonneg hbeta hP1.le
  have hc1 : beta / (P + 1) < 1 := by
    rw [div_lt_one hP1]
    linarith
  have hbase : 0 < 1 + V := by linarith
  have hratio0 : 0 ≤ V / (1 + V) := div_nonneg hV hbase.le
  have hratio1 : V / (1 + V) ≤ 1 := by
    rw [div_le_one hbase]
    linarith
  constructor
  · have : (beta / (P + 1)) * (V / (1 + V)) ≤ 1 := by
      simpa using mul_le_mul hc1.le hratio1 hratio0 (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  · exact sub_le_self _ (mul_nonneg hc0 hratio0)
/-- Pointwise derivative contraction of the weighted signal transform. -/
lemma intervalWeightedSignalTransform_deriv_abs_le
    {p : CM2Params} {T t P beta x : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hbeta : 0 ≤ beta) (hbetaP : beta < P)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |deriv
        (intervalDomainLift (intervalWeightedSignalTransform P beta (v t))) x| ≤
      (1 + intervalDomainLift (v t) x) ^ (-(beta / (P + 1))) *
        |deriv (intervalDomainLift (v t)) x| := by
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let c : ℝ := beta / (P + 1)
  let Z : ℝ → ℝ :=
    intervalDomainLift (intervalWeightedSignalTransform P beta (v t))
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV2 : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hVpos : 0 < V x := by
    exact intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT x
      (Set.Ioo_subset_Icc_self hx)
  have hbase : 0 < 1 + V x := by linarith
  have hVderiv : HasDerivAt V (deriv V x) x :=
    (Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
      isOpen_Ioo (hV2.mono Set.Ioo_subset_Icc_self) hx).1
  have hbaseDeriv : HasDerivAt (fun y => 1 + V y) (deriv V x) x := by
    exact hVderiv.const_add 1
  have hpowDeriv := hbaseDeriv.rpow_const (p := -c) (Or.inl (ne_of_gt hbase))
  have hcalc : HasDerivAt
      (fun y => V y * (1 + V y) ^ (-c))
      (deriv V x * (1 + V x) ^ (-c) +
        V x * ((-c) * (1 + V x) ^ (-c - 1) * deriv V x)) x := by
    convert hVderiv.mul hpowDeriv using 1 <;> (try rfl)
    ring
  have heq : Z =ᶠ[𝓝 x] (fun y => V y * (1 + V y) ^ (-c)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    simpa [Z, V, c] using
      intervalWeightedSignalTransform_lift_eq (P := P) (beta := beta)
        (f := v t) (Set.Ioo_subset_Icc_self hy)
  have hderiv : deriv Z x =
      deriv V x * (1 + V x) ^ (-c) +
        V x * ((-c) * (1 + V x) ^ (-c - 1) * deriv V x) :=
    (hcalc.congr_of_eventuallyEq heq).deriv
  have hpow_sub : (1 + V x) ^ (-c - 1) =
      (1 + V x) ^ (-c) / (1 + V x) := by
    simpa using Real.rpow_sub hbase (-c) 1
  have hfactor : deriv Z x =
      (1 + V x) ^ (-c) * (1 - c * (V x / (1 + V x))) * deriv V x := by
    rw [hderiv, hpow_sub]
    field_simp [ne_of_gt hbase]
    ring
  have hfac := weightedSignalTransform_deriv_factor_mem_unit
    hbeta hbetaP hVpos.le
  have hpow_nonneg : 0 ≤ (1 + V x) ^ (-c) := Real.rpow_nonneg hbase.le _
  rw [hfactor, abs_mul, abs_mul,
    abs_of_nonneg hpow_nonneg, abs_of_nonneg hfac.1]
  simpa [V, c, mul_assoc] using
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hfac.2 (abs_nonneg (deriv V x))) hpow_nonneg
/-- The transformed `(P+1)` power is exactly the paper's weighted signal. -/
lemma weightedSignalTransform_rpow_add_one
    {P beta V : ℝ} (hP1 : P + 1 ≠ 0) (hV : 0 ≤ V) :
    (V * (1 + V) ^ (-(beta / (P + 1)))) ^ (P + 1) =
      V ^ (P + 1) / (1 + V) ^ beta := by
  have hbase : 0 ≤ 1 + V := by linarith
  rw [Real.mul_rpow hV (Real.rpow_nonneg hbase _),
    ← Real.rpow_mul hbase]
  have hexp : -(beta / (P + 1)) * (P + 1) = -beta := by
    field_simp [hP1]
  rw [hexp, Real.rpow_neg hbase]
  simp only [div_eq_mul_inv]
/-- Algebra matching the transformed derivative weight with the elliptic
weighted-gradient integrand. -/
lemma weightedSignalTransform_gradient_weight_eq
    {P beta V D : ℝ} (hP1 : P + 1 ≠ 0) (hV : 0 ≤ V) :
    (V * (1 + V) ^ (-(beta / (P + 1)))) ^ (P - 1) *
        ((1 + V) ^ (-(beta / (P + 1))) * D) ^ 2 =
      V ^ (P - 1) / (1 + V) ^ beta * D ^ 2 := by
  have hbase : 0 ≤ 1 + V := by linarith
  have hbasepos : 0 < 1 + V := by linarith
  have hsq : ((1 + V) ^ (-(beta / (P + 1)))) ^ (2 : ℕ) =
      (1 + V) ^ (-(beta / (P + 1)) * 2) := by
    rw [← Real.rpow_mul_natCast hbase]
    norm_num
  have hexp : -(beta / (P + 1)) * (P - 1) +
      -(beta / (P + 1)) * 2 = -beta := by
    field_simp [hP1]
    ring
  have hpow :
      (1 + V) ^ (-(beta / (P + 1)) * (P - 1)) *
          (1 + V) ^ (-(beta / (P + 1)) * 2) =
        ((1 + V) ^ beta)⁻¹ := by
    rw [← Real.rpow_add hbasepos, hexp, Real.rpow_neg hbase]
  rw [Real.mul_rpow hV (Real.rpow_nonneg hbase _),
    ← Real.rpow_mul hbase, mul_pow, hsq]
  calc
    V ^ (P - 1) * (1 + V) ^ (-(beta / (P + 1)) * (P - 1)) *
          ((1 + V) ^ (-(beta / (P + 1)) * 2) * D ^ 2) =
        V ^ (P - 1) *
          ((1 + V) ^ (-(beta / (P + 1)) * (P - 1)) *
            (1 + V) ^ (-(beta / (P + 1)) * 2)) * D ^ 2 := by ring
    _ = V ^ (P - 1) / (1 + V) ^ beta * D ^ 2 := by
      rw [hpow]
      simp only [div_eq_mul_inv]
/-- The Agmon gradient integrand of the transformed signal is bounded by the
weighted elliptic-gradient integrand. -/
lemma intervalWeightedSignalTransform_gradient_pointwise_le
    {p : CM2Params} {T t P beta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hP : 1 < P) (hbeta : 0 ≤ beta) (hbetaP : beta < P) :
    ∀ X : intervalDomain.Point,
      (intervalWeightedSignalTransform P beta (v t) X) ^ (P - 1) *
          (intervalDomain.gradNorm
            (intervalWeightedSignalTransform P beta (v t)) X) ^ 2 ≤
        (v t X) ^ (P - 1) / (1 + v t X) ^ beta *
          (intervalDomain.gradNorm (v t) X) ^ 2 := by
  intro X
  let y : ℝ := X.1
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := X.2
  by_cases hy0 : y = 0
  · have hX0 : (X.1 : ℝ) = 0 := by simpa [y] using hy0
    have hz0 :=
      Chemotaxis.IntervalFullKernelRegularity.deriv_intervalDomainLift_eq_zero_at_zero
        (intervalWeightedSignalTransform P beta (v t))
    have hv0 :=
      Chemotaxis.IntervalFullKernelRegularity.deriv_intervalDomainLift_eq_zero_at_zero
        (v t)
    simp [intervalDomain, intervalDomainGradNorm, hX0, hz0, hv0]
  by_cases hy1 : y = 1
  · have hX1 : (X.1 : ℝ) = 1 := by simpa [y] using hy1
    have hz1 :=
      Chemotaxis.IntervalFullKernelRegularity.deriv_intervalDomainLift_eq_zero_at_one
        (intervalWeightedSignalTransform P beta (v t))
    have hv1 :=
      Chemotaxis.IntervalFullKernelRegularity.deriv_intervalDomainLift_eq_zero_at_one
        (v t)
    simp [intervalDomain, intervalDomainGradNorm, hX1, hz1, hv1]
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hyIcc.1 (Ne.symm hy0), lt_of_le_of_ne hyIcc.2 hy1⟩
  have hder := intervalWeightedSignalTransform_deriv_abs_le
    hsol ht0 htT hbeta hbetaP hyIoo
  have hsq :
      |deriv
        (intervalDomainLift (intervalWeightedSignalTransform P beta (v t))) y| ^ 2 ≤
      ((1 + intervalDomainLift (v t) y) ^ (-(beta / (P + 1))) *
        |deriv (intervalDomainLift (v t)) y|) ^ 2 := by
    exact (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (by
        linarith [intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT y hyIcc]) _)
        (abs_nonneg _))).2 hder
  have hz_nonneg : 0 ≤
      (intervalDomainLift (v t) y *
        (1 + intervalDomainLift (v t) y) ^ (-(beta / (P + 1)))) ^ (P - 1) :=
    Real.rpow_nonneg
      (mul_nonneg
        (intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT y hyIcc).le
        (Real.rpow_nonneg (by
          linarith [intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT y hyIcc]) _)) _
  have hmul := mul_le_mul_of_nonneg_left hsq hz_nonneg
  have halg := weightedSignalTransform_gradient_weight_eq
    (P := P) (beta := beta)
    (V := intervalDomainLift (v t) y)
    (D := |deriv (intervalDomainLift (v t)) y|)
    (by linarith : P + 1 ≠ 0)
    (intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT y hyIcc).le
  have hsimpa := (hmul.trans_eq halg)
  simp only [intervalDomainLift, hyIcc, ↓reduceDIte, sq_abs, intervalWeightedSignalTransform,
             intervalDomain, intervalDomainGradNorm, ge_iff_le] at hsimpa ⊢; exact hsimpa
/-- Endpoint-safe integrability of the ordinary weighted gradient integrand
for a positive closed-`C²` interval function. -/
lemma intervalDomainLift_rpow_grad_sq_intervalIntegrable
    {q : ℝ} (hq : q ≠ 0) {f : intervalDomain.Point → ℝ}
    (hfpos : ∀ X, 0 < f X)
    (hfC2 : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable
      (fun x => intervalDomainLift f x ^ (q - 2) *
        deriv (intervalDomainLift f) x ^ 2) volume 0 1 := by
  have hchain := intervalDomainLift_rpow_deriv_sq_intervalIntegrable
    (q := q) hfpos hfC2
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hscaled := hchain.const_mul (4 / q ^ 2)
  refine hscaled.congr ?_
  intro x hx
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact ⟨le_of_lt hx.1, hx.2⟩
  have hfactor := rpow_half_deriv_sq_factor
    (a := intervalDomainLift f x) (b := deriv (intervalDomainLift f) x) (q := q)
    (intervalDomainLift_pos_on_Icc hfpos x hxIcc).le
  dsimp
  rw [hfactor]
  field_simp [hq2]
/-- Integral version of the transformed-gradient contraction. -/
lemma intervalDomain_weightedSignalTransform_gradient_integral_le
    {p : CM2Params} {T t P : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hP : 1 < P) (hbetaP : p.β < P) :
    intervalDomain.integral (fun X =>
      (intervalWeightedSignalTransform P p.β (v t) X) ^ (P - 1) *
        (intervalDomain.gradNorm
          (intervalWeightedSignalTransform P p.β (v t)) X) ^ 2) ≤
      ∫ x in (0 : ℝ)..1,
        intervalDomainLift (v t) x ^ (P - 1) *
          (1 + intervalDomainLift (v t) x) ^ (-p.β) *
            deriv (intervalDomainLift (v t)) x ^ 2 := by
  let z : intervalDomain.Point → ℝ :=
    intervalWeightedSignalTransform P p.β (v t)
  let Z : ℝ → ℝ := intervalDomainLift z
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hzpos : ∀ X, 0 < z X := by
    exact intervalWeightedSignalTransform_pos
      (fun X => by
        have hv := intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT X.1 X.2
        have hsimpa := hv
        simp only [intervalDomainLift, mem_Icc, intervalDomain_point_zero_le,
                   intervalDomain_point_le_one, and_self, ↓reduceDIte, gt_iff_lt] at hsimpa ⊢;
                   exact hsimpa)
  have hzC2 : ContDiffOn ℝ 2 Z (Set.Icc (0 : ℝ) 1) := by
    simpa [z, Z] using
      intervalWeightedSignalTransform_contDiffOn_two
        (P := P) (beta := p.β) hsol ht0 htT
  have hleftActual : IntervalIntegrable
      (fun x => Z x ^ (P - 1) * deriv Z x ^ 2) volume 0 1 := by
    simpa [show P + 1 - 2 = P - 1 by ring] using
      intervalDomainLift_rpow_grad_sq_intervalIntegrable
        (q := P + 1) (by linarith) hzpos hzC2
  have hleftInt : IntervalIntegrable
      (intervalDomainLift (fun X => z X ^ (P - 1) *
        (intervalDomain.gradNorm z X) ^ 2)) volume 0 1 := by
    refine hleftActual.congr ?_
    intro x hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      exact ⟨le_of_lt hx.1, hx.2⟩
    simp [z, Z, intervalDomainLift, intervalDomain,
      intervalDomainGradNorm, hxIcc, sq_abs]
  have hV2 : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hVpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < V x := by
    simpa [V] using intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT
  have hdVcont : ContinuousOn (deriv V) (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using
      (resolverGradReal_contDiffOn_Icc hsol ht).continuousOn.congr
        (fun x hx => solution_lift_v_deriv_eq_resolverGrad_Icc hsol ht hx)
  have hrightInt : IntervalIntegrable
      (fun x => V x ^ (P - 1) * (1 + V x) ^ (-p.β) *
        deriv V x ^ 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((hV2.continuousOn.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hVpos x hx)))).mul
        ((continuousOn_const.add hV2.continuousOn).rpow_const
          (fun x hx => Or.inl (ne_of_gt (by
            have : 0 < 1 + V x := by linarith [hVpos x hx]
            simpa only [Pi.add_apply] using this))))).mul (hdVcont.pow 2)
  change (∫ x in (0 : ℝ)..1,
      intervalDomainLift (fun X => z X ^ (P - 1) *
        (intervalDomain.gradNorm z X) ^ 2) x) ≤
    ∫ x in (0 : ℝ)..1,
      V x ^ (P - 1) * (1 + V x) ^ (-p.β) * deriv V x ^ 2
  exact intervalIntegral.integral_mono_on (by norm_num) hleftInt hrightInt
    (fun x hx => by
      let X : intervalDomain.Point := ⟨x, hx⟩
      have hpoint := intervalWeightedSignalTransform_gradient_pointwise_le
        hsol ht0 htT hP p.hβ hbetaP X
      have hvX : 0 < v t X := by
        have hv := intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT x hx
        simpa [X, intervalDomainLift, hx] using hv
      simp only [div_eq_mul_inv] at hpoint
      rw [← Real.rpow_neg (by linarith [hvX] : 0 ≤ 1 + v t X)] at hpoint
      simpa [X, z, Z, V, intervalDomainLift, intervalDomain,
        intervalDomainGradNorm, hx, sq_abs] using hpoint)
/-- Rewrite an abstract weighted interval power integral as its concrete lift
integral with a negative real-power weight. -/
lemma intervalDomain_weightedPower_integral_eq_lift
    {p : CM2Params} {T t a : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (f : intervalDomain.Point → ℝ) :
    intervalDomain.integral
        (fun X => f X ^ a / (1 + v t X) ^ p.β) =
      ∫ x in (0 : ℝ)..1,
        intervalDomainLift f x ^ a *
          (1 + intervalDomainLift (v t) x) ^ (-p.β) := by
  change (∫ x in (0 : ℝ)..1,
      intervalDomainLift (fun X => f X ^ a / (1 + v t X) ^ p.β) x) = _
  apply intervalIntegral.integral_congr
  intro x hx
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
  let X : intervalDomain.Point := ⟨x, hxIcc⟩
  have hvX : 0 < v t X := by
    have hv := intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT x hxIcc
    simpa [X, intervalDomainLift, hxIcc] using hv
  simp only [intervalDomainLift, hxIcc, dif_pos]
  change f X ^ a / (1 + v t X) ^ p.β =
    f X ^ a * (1 + v t X) ^ (-p.β)
  rw [Real.rpow_neg (by linarith [hvX] : 0 ≤ 1 + v t X)]
  simp only [div_eq_mul_inv]
/-- The transformed signal moment is exactly the weighted signal moment. -/
lemma intervalDomain_weightedSignalTransform_power_integral_eq
    {p : CM2Params} {T t P : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) (hP : 1 < P) :
    intervalDomain.integral (fun X =>
      (intervalWeightedSignalTransform P p.β (v t) X) ^ (P + 1)) =
    intervalDomain.integral (fun X =>
      (v t X) ^ (P + 1) / (1 + v t X) ^ p.β) := by
  change (∫ x in (0 : ℝ)..1,
      intervalDomainLift (fun X =>
        intervalWeightedSignalTransform P p.β (v t) X ^ (P + 1)) x) =
    ∫ x in (0 : ℝ)..1,
      intervalDomainLift (fun X =>
        v t X ^ (P + 1) / (1 + v t X) ^ p.β) x
  apply intervalIntegral.integral_congr
  intro x hx
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
  let X : intervalDomain.Point := ⟨x, hxIcc⟩
  have hvX : 0 ≤ v t X := by
    have hv := intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT x hxIcc
    simpa [X, intervalDomainLift, hxIcc] using hv.le
  simpa [X, intervalWeightedSignalTransform, intervalDomainLift, hxIcc] using
    weightedSignalTransform_rpow_add_one
      (P := P) (beta := p.β) (V := v t X) (by linarith) hvX
/-- The transformed mass is the last integral in Proposition 2.3. -/
lemma intervalDomain_weightedSignalTransform_mass_integral_eq
    {p : CM2Params} {T t P : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomain.integral (intervalWeightedSignalTransform P p.β (v t)) =
      intervalDomain.integral
        (fun X => v t X / (1 + v t X) ^ (p.β / (P + 1))) := by
  change (∫ x in (0 : ℝ)..1,
      intervalDomainLift (intervalWeightedSignalTransform P p.β (v t)) x) =
    ∫ x in (0 : ℝ)..1,
      intervalDomainLift
        (fun X => v t X / (1 + v t X) ^ (p.β / (P + 1))) x
  apply intervalIntegral.integral_congr
  intro x hx
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
  let X : intervalDomain.Point := ⟨x, hxIcc⟩
  have hvX : 0 < v t X := by
    have hv := intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT x hxIcc
    simpa [X, intervalDomainLift, hxIcc] using hv
  simp only [intervalDomainLift, hxIcc, dif_pos]
  change v t X * (1 + v t X) ^ (-(p.β / (P + 1))) =
    v t X / (1 + v t X) ^ (p.β / (P + 1))
  rw [Real.rpow_neg (by linarith [hvX] : 0 ≤ 1 + v t X)]
  simp only [div_eq_mul_inv]
end Chemotaxis.Paper2
end
end

open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open Chemotaxis

theorem solution (p : CM2Params) :
    Proposition_2_3 intervalDomain p := by
  intro T _hT u v hsol P hPmax eps heps
  have hP : 1 < P := lt_of_le_of_lt (le_max_left _ _) hPmax
  have hbetaP : p.β < P := lt_of_le_of_lt (le_max_right _ _) hPmax
  obtain ⟨Cgrad, hCgrad, hgrad⟩ :=
    intervalDomain_weightedSignal_gradient_bound hsol hP hbetaP
  let delta : ℝ := eps / Cgrad
  have hdelta : 0 < delta := div_pos heps hCgrad
  obtain ⟨Ceps, hCeps, hagmon⟩ :=
    unitIntervalPositiveAgmonInterpolation (P + 1) (by linarith) delta hdelta
  refine ⟨Ceps, hCeps, ?_⟩
  intro t ht0 htT
  let z : intervalDomain.Point → ℝ :=
    intervalWeightedSignalTransform P p.β (v t)
  have hzpos : ∀ X, 0 < z X := by
    exact intervalWeightedSignalTransform_pos
      (fun X => by
        have hv := intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT X.1 X.2
        have hsimpa := hv
        simp only [intervalDomainLift, mem_Icc, intervalDomain_point_zero_le,
                   intervalDomain_point_le_one, and_self, ↓reduceDIte, gt_iff_lt] at hsimpa ⊢;
                   exact hsimpa)
  have hzC2 : ContDiffOn ℝ 2 (intervalDomainLift z)
      (Set.Icc (0 : ℝ) 1) := by
    simpa [z] using
      intervalWeightedSignalTransform_contDiffOn_two
        (P := P) (beta := p.β) hsol ht0 htT
  have hag := hagmon z hzpos hzC2
  have htrans := intervalDomain_weightedSignalTransform_gradient_integral_le
    hsol ht0 htT hP hbetaP
  have hG := hgrad t ht0 htT
  have hsourceEq := intervalDomain_weightedPower_integral_eq_lift
    (p := p) (a := p.γ * (P + 1)) hsol ht0 htT (u t)
  have hdeltaC : delta * Cgrad = eps := by
    dsimp [delta]
    field_simp [ne_of_gt hCgrad]
  have hgradSource :
      delta * intervalDomain.integral (fun X =>
        z X ^ (P - 1) * (intervalDomain.gradNorm z X) ^ 2) ≤
      eps * intervalDomain.integral (fun X =>
        (u t X) ^ (p.γ * (P + 1)) / (1 + v t X) ^ p.β) := by
    calc
      delta * intervalDomain.integral (fun X =>
          z X ^ (P - 1) * (intervalDomain.gradNorm z X) ^ 2) ≤
        delta * (∫ x in (0 : ℝ)..1,
          intervalDomainLift (v t) x ^ (P - 1) *
            (1 + intervalDomainLift (v t) x) ^ (-p.β) *
              deriv (intervalDomainLift (v t)) x ^ 2) :=
        mul_le_mul_of_nonneg_left (by simpa [z] using htrans) hdelta.le
      _ ≤ delta * (Cgrad * (∫ x in (0 : ℝ)..1,
          intervalDomainLift (u t) x ^ (p.γ * (P + 1)) *
            (1 + intervalDomainLift (v t) x) ^ (-p.β))) :=
        mul_le_mul_of_nonneg_left hG hdelta.le
      _ = eps * intervalDomain.integral (fun X =>
          (u t X) ^ (p.γ * (P + 1)) / (1 + v t X) ^ p.β) := by
        calc
          delta * (Cgrad * (∫ x in (0 : ℝ)..1,
              intervalDomainLift (u t) x ^ (p.γ * (P + 1)) *
                (1 + intervalDomainLift (v t) x) ^ (-p.β))) =
            (delta * Cgrad) * (∫ x in (0 : ℝ)..1,
              intervalDomainLift (u t) x ^ (p.γ * (P + 1)) *
                (1 + intervalDomainLift (v t) x) ^ (-p.β)) := by ring
          _ = eps * (∫ x in (0 : ℝ)..1,
              intervalDomainLift (u t) x ^ (p.γ * (P + 1)) *
                (1 + intervalDomainLift (v t) x) ^ (-p.β)) := by rw [hdeltaC]
          _ = eps * intervalDomain.integral (fun X =>
              (u t X) ^ (p.γ * (P + 1)) /
                (1 + v t X) ^ p.β) := by rw [hsourceEq]
  have hfinal :
      intervalDomain.integral (fun X => z X ^ (P + 1)) ≤
        eps * intervalDomain.integral (fun X =>
          (u t X) ^ (p.γ * (P + 1)) / (1 + v t X) ^ p.β) +
        Ceps * (intervalDomain.integral z) ^ (P + 1) := by
    calc
      intervalDomain.integral (fun X => z X ^ (P + 1)) ≤
          delta * intervalDomain.integral (fun X =>
            z X ^ (P + 1 - 2) * (intervalDomain.gradNorm z X) ^ 2) +
            Ceps * (intervalDomain.integral z) ^ (P + 1) := hag
      _ = delta * intervalDomain.integral (fun X =>
            z X ^ (P - 1) * (intervalDomain.gradNorm z X) ^ 2) +
            Ceps * (intervalDomain.integral z) ^ (P + 1) := by ring_nf
      _ ≤ eps * intervalDomain.integral (fun X =>
            (u t X) ^ (p.γ * (P + 1)) / (1 + v t X) ^ p.β) +
            Ceps * (intervalDomain.integral z) ^ (P + 1) :=
        add_le_add hgradSource (le_refl _)
  rw [intervalDomain_weightedSignalTransform_power_integral_eq
      hsol ht0 htT hP,
    intervalDomain_weightedSignalTransform_mass_integral_eq
      hsol ht0 htT] at hfinal
  simpa [z] using hfinal
