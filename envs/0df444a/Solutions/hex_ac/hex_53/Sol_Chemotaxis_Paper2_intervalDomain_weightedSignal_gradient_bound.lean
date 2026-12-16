-- Prove2me | solution 1 for Chemotaxis.Paper2.intervalDomain_weightedSignal_gradient_bound
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:24:57.732564+00:00
-- url     : https://prove2.me/submissions/7ce1d4a3-de65-45d6-9356-2a0cbe30346a

import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_f1.hex_b9.Def_Chemotaxis_Paper2_IntervalDomainL2UEnergyInequality
import Definitions.hex_31.hex_eb.Def_Chemotaxis_Paper2_IntervalDomainWeightedGradientEstimate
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
import Theorems.hex_a3.hex_91.Thm_Chemotaxis_Paper2_intervalDomain_weightedSignal_gradient_preestimate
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
/-- Pointwise Young absorption preserving the exact signal weight. -/
lemma weightedSignal_source_young
    {mu nu P beta gamma U V C : ℝ}
    (hP : 1 < P) (hU : 0 < U) (hV : 0 < V)
    (hY : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      nu * A * B ^ P ≤ mu / 2 * B ^ (P + 1) + C * A ^ (P + 1)) :
    nu * (U ^ gamma * V ^ P * (1 + V) ^ (-beta)) ≤
      mu / 2 * (V ^ (P + 1) * (1 + V) ^ (-beta)) +
        C * (U ^ (gamma * (P + 1)) * (1 + V) ^ (-beta)) := by
  let c : ℝ := beta / (P + 1)
  let A : ℝ := U ^ gamma * (1 + V) ^ (-c)
  let B : ℝ := V * (1 + V) ^ (-c)
  have hP1 : P + 1 ≠ 0 := by linarith
  have hbase : 0 < 1 + V := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hy := hY A B hA hB
  have hBpowP : B ^ P = V ^ P * (1 + V) ^ (-c * P) := by
    dsimp [B]
    rw [Real.mul_rpow hV.le (Real.rpow_nonneg hbase.le _),
      ← Real.rpow_mul hbase.le]
  have hweight : (1 + V) ^ (-c) * (1 + V) ^ (-c * P) =
      (1 + V) ^ (-beta) := by
    rw [← Real.rpow_add hbase]
    congr 1
    dsimp [c]
    field_simp [hP1]
    ring
  have hleft : nu * A * B ^ P =
      nu * (U ^ gamma * V ^ P * (1 + V) ^ (-beta)) := by
    rw [hBpowP]
    dsimp [A]
    calc
      nu * (U ^ gamma * (1 + V) ^ (-c)) *
          (V ^ P * (1 + V) ^ (-c * P)) =
        nu * (U ^ gamma * V ^ P *
          ((1 + V) ^ (-c) * (1 + V) ^ (-c * P))) := by ring
      _ = nu * (U ^ gamma * V ^ P * (1 + V) ^ (-beta)) := by rw [hweight]
  have hBpow : B ^ (P + 1) =
      V ^ (P + 1) * (1 + V) ^ (-beta) := by
    calc
      B ^ (P + 1) = V ^ (P + 1) / (1 + V) ^ beta := by
        simpa [B, c] using
          weightedSignalTransform_rpow_add_one
            (P := P) (beta := beta) (V := V) hP1 hV.le
      _ = V ^ (P + 1) * (1 + V) ^ (-beta) := by
        rw [Real.rpow_neg hbase.le]
        simp only [div_eq_mul_inv]
  have hApow : A ^ (P + 1) =
      U ^ (gamma * (P + 1)) * (1 + V) ^ (-beta) := by
    dsimp [A]
    rw [Real.mul_rpow (Real.rpow_nonneg hU.le _)
        (Real.rpow_nonneg hbase.le _),
      ← Real.rpow_mul hU.le, ← Real.rpow_mul hbase.le]
    congr 1
    dsimp [c]
    field_simp [hP1]
  rw [hleft, hBpow, hApow] at hy
  exact hy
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
    {p : CM2Params} {T P : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hP : 1 < P) (hbetaP : p.β < P) :
    ∃ Cgrad > 0, ∀ t, 0 < t → t < T →
      (∫ x in (0 : ℝ)..1,
        intervalDomainLift (v t) x ^ (P - 1) *
          (1 + intervalDomainLift (v t) x) ^ (-p.β) *
            deriv (intervalDomainLift (v t)) x ^ 2) ≤
        Cgrad * (∫ x in (0 : ℝ)..1,
          intervalDomainLift (u t) x ^ (p.γ * (P + 1)) *
            (1 + intervalDomainLift (v t) x) ^ (-p.β)) := by
  obtain ⟨C0, hC0, hY⟩ :=
    elliptic_source_young_exists p.hμ p.hν (by linarith : 1 < P + 1)
  let Cgrad : ℝ := C0 / (P - p.β)
  have hden : 0 < P - p.β := sub_pos.mpr hbetaP
  have hCgrad : 0 < Cgrad := div_pos hC0 hden
  refine ⟨Cgrad, hCgrad, ?_⟩
  intro t ht0 htT
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let G : ℝ := ∫ x in (0 : ℝ)..1,
    V x ^ (P - 1) * (1 + V x) ^ (-p.β) * deriv V x ^ 2
  let A : ℝ := ∫ x in (0 : ℝ)..1,
    V x ^ (P + 1) * (1 + V x) ^ (-p.β)
  let B : ℝ := ∫ x in (0 : ℝ)..1,
    U x ^ (p.γ * (P + 1)) * (1 + V x) ^ (-p.β)
  let Cross : ℝ := ∫ x in (0 : ℝ)..1,
    U x ^ p.γ * V x ^ P * (1 + V x) ^ (-p.β)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV2 : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
  have hVpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < V x := by
    simpa [V] using intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT
  have hUpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < U x := by
    intro x hx
    simpa [U] using solution_lift_pos hsol ht x hx
  have hbase_ne : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ((fun _ : ℝ => (1 : ℝ)) + V) x ≠ 0 := by
    intro x hx
    simpa only [Pi.add_apply] using
      ne_of_gt (show 0 < 1 + V x by linarith [hVpos x hx])
  have hbasecont : ContinuousOn (fun x => (1 + V x) ^ (-p.β))
      (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_const.add hV2.continuousOn).rpow_const
      (fun x hx => Or.inl (hbase_ne x hx))
  have hAint : IntervalIntegrable
      (fun x => V x ^ (P + 1) * (1 + V x) ^ (-p.β)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (hV2.continuousOn.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hVpos x hx)))).mul hbasecont
  have hBint : IntervalIntegrable
      (fun x => U x ^ (p.γ * (P + 1)) *
        (1 + V x) ^ (-p.β)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (hUcont.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul hbasecont
  have hCrossInt : IntervalIntegrable
      (fun x => U x ^ p.γ * V x ^ P *
        (1 + V x) ^ (-p.β)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((hUcont.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul
        (hV2.continuousOn.rpow_const
          (fun x hx => Or.inl (ne_of_gt (hVpos x hx))))).mul hbasecont
  have hYoungInt : p.ν * Cross ≤ p.μ / 2 * A + C0 * B := by
    have hY' : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
        p.ν * A * B ^ P ≤
          p.μ / 2 * B ^ (P + 1) + C0 * A ^ (P + 1) := by
      intro X Y hX hY0
      simpa using hY X Y hX hY0
    dsimp [Cross, A, B]
    calc
      p.ν * (∫ x in (0 : ℝ)..1,
          U x ^ p.γ * V x ^ P * (1 + V x) ^ (-p.β)) =
        ∫ x in (0 : ℝ)..1,
          p.ν * (U x ^ p.γ * V x ^ P * (1 + V x) ^ (-p.β)) :=
            by rw [intervalIntegral.integral_const_mul]
      _ ≤ ∫ x in (0 : ℝ)..1,
          p.μ / 2 * (V x ^ (P + 1) * (1 + V x) ^ (-p.β)) +
            C0 * (U x ^ (p.γ * (P + 1)) *
              (1 + V x) ^ (-p.β)) :=
        intervalIntegral.integral_mono_on (by norm_num)
          (hCrossInt.const_mul p.ν)
          ((hAint.const_mul (p.μ / 2)).add (hBint.const_mul C0))
          (fun x hx => weightedSignal_source_young hP
            (hUpos x hx) (hVpos x hx) hY')
      _ = p.μ / 2 * (∫ x in (0 : ℝ)..1,
          V x ^ (P + 1) * (1 + V x) ^ (-p.β)) +
            C0 * (∫ x in (0 : ℝ)..1,
              U x ^ (p.γ * (P + 1)) * (1 + V x) ^ (-p.β)) := by
        rw [intervalIntegral.integral_add
            (hAint.const_mul (p.μ / 2)) (hBint.const_mul C0),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
  have hpre := intervalDomain_weightedSignal_gradient_preestimate
    (P := P) hsol ht0 htT
  have hpre' : (P - p.β) * G + p.μ * A ≤ p.ν * Cross := by
    simpa [G, A, Cross, V, U] using hpre
  have hAnonneg : 0 ≤ A := by
    dsimp [A]
    exact intervalIntegral.integral_nonneg (by norm_num) fun x hx =>
      mul_nonneg (Real.rpow_nonneg (hVpos x hx).le _)
        (Real.rpow_nonneg (by linarith [hVpos x hx]) _)
  have hGB : (P - p.β) * G ≤ C0 * B := by
    nlinarith [mul_nonneg p.hμ.le hAnonneg]
  dsimp [Cgrad]
  change G ≤ C0 / (P - p.β) * B
  rw [show C0 / (P - p.β) * B = (C0 * B) / (P - p.β) by ring]
  exact (le_div_iff₀ hden).2 (by simpa [mul_comm] using hGB)
