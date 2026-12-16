-- Prove2me | solution 1 for Chemotaxis.Paper2.intervalDomain_weightedGradientEstimate_of_classical_beta_explicit
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:18:56.509272+00:00
-- url     : https://prove2.me/submissions/be637717-96e5-4954-857b-a854710a9a3a

import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_04.hex_02.Def_Chemotaxis_Paper2_IntervalDomainL2UEnergyCombine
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
import Theorems.hex_8a.hex_20.Thm_Chemotaxis_Paper2_intervalDomain_elliptic_log_gradient_bound
import Theorems.hex_dd.hex_64.Thm_Chemotaxis_Paper2_intervalDomain_elliptic_power_preestimate
import Theorems.hex_5f.hex_34.Thm_Chemotaxis_Paper3_interval_elliptic_lower_bound_of_source_ge

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
lemma Theta_beta_pos {beta : ℝ} (hbeta : 0 < beta) :
    0 < Theta_beta beta := by
  unfold Theta_beta
  positivity
lemma Theta_beta_zero :
    Theta_beta 0 = 1 := by
  norm_num [Theta_beta]
lemma Theta_beta_pos_of_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 < Theta_beta beta := by
  by_cases hzero : beta = 0
  · subst beta
    rw [Theta_beta_zero]
    norm_num
  · exact Theta_beta_pos (lt_of_le_of_ne hbeta (Ne.symm hzero))
lemma Psi_beta_eq_beta_mul_Theta_beta {beta : ℝ} (hbeta : 0 < beta) :
    Psi_beta beta = beta * Theta_beta beta := by
  have hden_pos : 0 < 1 + beta := by linarith
  unfold Psi_beta Theta_beta
  rw [Real.div_rpow hbeta.le hden_pos.le]
  rw [show 1 + beta = beta + 1 by ring]
  rw [Real.rpow_add_one hbeta.ne' beta]
  have hden_nonneg : 0 ≤ beta + 1 := by linarith
  rw [Real.rpow_neg hden_nonneg]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos (by linarith : 0 < beta + 1) (beta + 1))]
/-- Direct scalar form of Paper2 Lemma 2.5, without going through the
theorem-shaped `Prop` wrapper. -/
theorem Lemma_2_5_direct
    {beta v : ℝ} (hbeta : 0 < beta) (hv : 0 < v) :
    beta * v / (1 + v) ^ (1 + beta) ≤ Psi_beta beta := by
  have hden_pos : 0 < 1 + beta := by linarith
  have hvden_pos : 0 < 1 + v := by linarith
  have hweights : 1 / (1 + beta) + beta / (1 + beta) = 1 := by
    field_simp [ne_of_gt hden_pos]
  have hgm :=
    Real.geom_mean_le_arith_mean2_weighted
      (show 0 ≤ 1 / (1 + beta) by positivity)
      (show 0 ≤ beta / (1 + beta) by positivity)
      (mul_nonneg hbeta.le hv.le)
      (show 0 ≤ (1 : ℝ) by norm_num)
      hweights
      (p₁ := beta * v) (p₂ := 1)
  have hgm' :
      (beta * v) ^ (1 / (1 + beta)) ≤ beta * (1 + v) / (1 + beta) := by
    calc
      (beta * v) ^ (1 / (1 + beta))
          ≤ beta / (beta + 1) + (beta + 1)⁻¹ * (beta * v) := by
            simpa [Real.one_rpow, one_div, add_comm] using hgm
      _ = beta * (1 + v) / (1 + beta) := by
            field_simp [ne_of_gt hden_pos]
            ring
  have hpow :=
    Real.rpow_le_rpow
      (Real.rpow_nonneg (mul_nonneg hbeta.le hv.le) _)
      hgm' (show 0 ≤ 1 + beta by linarith)
  have hleft_eq :
      ((beta * v) ^ (1 / (1 + beta))) ^ (1 + beta) = beta * v := by
    rw [← Real.rpow_mul (mul_nonneg hbeta.le hv.le)]
    have hprod : 1 / (1 + beta) * (1 + beta) = 1 := by
      field_simp [ne_of_gt hden_pos]
    rw [hprod, Real.rpow_one]
  have hrhs_eq :
      (beta * (1 + v) / (1 + beta)) ^ (1 + beta) =
        Psi_beta beta * (1 + v) ^ (1 + beta) := by
    have hbase : beta * (1 + v) / (1 + beta) = (beta / (1 + beta)) * (1 + v) := by
      ring
    rw [hbase]
    rw [Real.mul_rpow (div_nonneg hbeta.le hden_pos.le) hvden_pos.le]
    rfl
  have hmain : beta * v ≤ Psi_beta beta * (1 + v) ^ (1 + beta) := by
    rw [hleft_eq, hrhs_eq] at hpow
    exact hpow
  have hden_rpow_pos : 0 < (1 + v) ^ (1 + beta) :=
    Real.rpow_pos_of_pos hvden_pos _
  exact (div_le_iff₀ hden_rpow_pos).mpr hmain
/-- Normalized `Theta_beta` form of Paper2 Lemma 2.5.  This is the same sharp
bound after dividing the Lemma 2.5 expression by the positive parameter
`beta`. -/
theorem Lemma_2_5_normalized_Theta_bound
    {beta v : ℝ} (hbeta : 0 < beta) (hv : 0 < v) :
    v / (1 + v) ^ (1 + beta) ≤ Theta_beta beta := by
  have h :=
    Chemotaxis.Paper2.Lemma_2_5_direct (beta := beta) (v := v) hbeta hv
  rw [Psi_beta_eq_beta_mul_Theta_beta hbeta] at h
  have hmul :
      beta * (v / (1 + v) ^ (1 + beta)) ≤
        beta * Theta_beta beta := by
    simpa [mul_div_assoc] using h
  exact le_of_mul_le_mul_left hmul hbeta
end
end Chemotaxis.Paper2
end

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
theorem intervalDomain_elliptic_power_estimate_of_young
    {p : CM2Params} {T t q C0 : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) (hq : 1 < q)
    (hC0 : 0 < C0)
    (hY : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      p.ν * A * B ^ (q - 1) ≤ p.μ / 2 * B ^ q + C0 * A ^ q) :
    (∫ x in (0 : ℝ)..1, intervalDomainLift (v t) x ^ q) ≤
      (2 * C0 / p.μ) * (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ (p.γ * q)) := by
  have _ := hC0
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let U : ℝ → ℝ := intervalDomainLift (u t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hVpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < V x := by
    simpa [V] using intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT
  have hUpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < U x := by
    intro x hx
    simpa [U] using solution_lift_pos hsol ht x hx
  have hVcont : ContinuousOn V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
  have hVqint : IntervalIntegrable (fun x => V x ^ q) volume 0 1 := by
    have hc : ContinuousOn (fun x => V x ^ q) (Set.Icc (0 : ℝ) 1) :=
      hVcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hVpos x hx)))
    have hcu : ContinuousOn (fun x => V x ^ q) (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hc
    exact hcu.intervalIntegrable
  have hUqint : IntervalIntegrable (fun x => U x ^ (p.γ * q)) volume 0 1 := by
    have hc : ContinuousOn (fun x => U x ^ (p.γ * q)) (Set.Icc (0 : ℝ) 1) :=
      hUcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))
    have hcu : ContinuousOn (fun x => U x ^ (p.γ * q)) (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hc
    exact hcu.intervalIntegrable
  have hsourceInt : IntervalIntegrable
      (fun x => p.ν * (U x ^ p.γ * V x ^ (q - 1))) volume 0 1 := by
    have hc : ContinuousOn (fun x => p.ν * (U x ^ p.γ * V x ^ (q - 1)))
        (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
      exact continuousOn_const.mul
        ((hUcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul
          (hVcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hVpos x hx)))))
    exact hc.intervalIntegrable
  have hrightInt : IntervalIntegrable
      (fun x => p.μ / 2 * V x ^ q + C0 * U x ^ (p.γ * q)) volume 0 1 :=
    (hVqint.const_mul (p.μ / 2)).add (hUqint.const_mul C0)
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      p.ν * (U x ^ p.γ * V x ^ (q - 1)) ≤
        p.μ / 2 * V x ^ q + C0 * U x ^ (p.γ * q) := by
    intro x hx
    have hy := hY (U x ^ p.γ) (V x)
      (Real.rpow_nonneg (hUpos x hx).le _) (hVpos x hx).le
    have hpow : (U x ^ p.γ) ^ q = U x ^ (p.γ * q) := by
      rw [← Real.rpow_mul (hUpos x hx).le]
    simpa [mul_assoc, hpow] using hy
  have hint_le :
      (∫ x in (0 : ℝ)..1, p.ν * (U x ^ p.γ * V x ^ (q - 1))) ≤
        ∫ x in (0 : ℝ)..1, p.μ / 2 * V x ^ q + C0 * U x ^ (p.γ * q) :=
    intervalIntegral.integral_mono_on (by norm_num) hsourceInt hrightInt hpt
  have hpre := intervalDomain_elliptic_power_preestimate hsol ht0 htT hq
  have hcombined :
      p.μ * (∫ x in (0 : ℝ)..1, V x ^ q) ≤
        p.μ / 2 * (∫ x in (0 : ℝ)..1, V x ^ q) +
          C0 * (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)) := by
    calc
      p.μ * (∫ x in (0 : ℝ)..1, V x ^ q) ≤
          p.ν * (∫ x in (0 : ℝ)..1, U x ^ p.γ * V x ^ (q - 1)) := by
        simpa [V, U] using hpre
      _ = ∫ x in (0 : ℝ)..1, p.ν * (U x ^ p.γ * V x ^ (q - 1)) := by
        rw [intervalIntegral.integral_const_mul]
      _ ≤ ∫ x in (0 : ℝ)..1,
          p.μ / 2 * V x ^ q + C0 * U x ^ (p.γ * q) := hint_le
      _ = p.μ / 2 * (∫ x in (0 : ℝ)..1, V x ^ q) +
          C0 * (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)) := by
        rw [intervalIntegral.integral_add
            (hVqint.const_mul (p.μ / 2)) (hUqint.const_mul C0),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hhalf : p.μ / 2 * (∫ x in (0 : ℝ)..1, V x ^ q) ≤
      C0 * (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)) := by linarith
  change (∫ x in (0 : ℝ)..1, V x ^ q) ≤
    (2 * C0 / p.μ) * (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q))
  rw [show (2 * C0 / p.μ) * (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)) =
      (2 * C0 * (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q))) / p.μ by ring]
  apply (le_div_iff₀ p.hμ).2
  nlinarith
theorem elliptic_log_weight_pointwise
    {mu q V d : ℝ} (hmu : 0 < mu) (hq : 1 < q) (hV : 0 < V)
    (hd : |d| ≤ Real.sqrt mu * V) :
    |d| ^ (2 * q) / V ^ q ≤ mu ^ q * V ^ q := by
  have h2q : 0 ≤ 2 * q := mul_nonneg (by norm_num) (zero_lt_one.trans hq).le
  have hden : 0 < V ^ q := Real.rpow_pos_of_pos hV _
  have hpowle : |d| ^ (2 * q) ≤ (Real.sqrt mu * V) ^ (2 * q) :=
    Real.rpow_le_rpow (abs_nonneg d) hd h2q
  calc
    |d| ^ (2 * q) / V ^ q ≤ (Real.sqrt mu * V) ^ (2 * q) / V ^ q :=
      (div_le_div_iff_of_pos_right hden).2 hpowle
    _ = mu ^ q * V ^ q := by
      have hk : 0 ≤ Real.sqrt mu := Real.sqrt_nonneg _
      have hkpow : (Real.sqrt mu) ^ (2 * q) = mu ^ q := by
        calc
          (Real.sqrt mu) ^ (2 * q) =
              ((Real.sqrt mu) ^ (2 : ℝ)) ^ q := Real.rpow_mul hk 2 q
          _ = mu ^ q := by
            have hs : (Real.sqrt mu) ^ (2 : ℝ) = mu := by
              simpa using Real.sq_sqrt hmu.le
            rw [hs]
      have hVpow : V ^ (2 * q) / V ^ q = V ^ q := by
        rw [← Real.rpow_sub hV]
        congr 1
        ring
      rw [Real.mul_rpow hk hV.le, hkpow]
      calc
        mu ^ q * V ^ (2 * q) / V ^ q = mu ^ q * (V ^ (2 * q) / V ^ q) := by ring
        _ = mu ^ q * V ^ q := by rw [hVpow]
theorem elliptic_denominator_weight_pointwise
    {mu beta q V d : ℝ} (hmu : 0 < mu) (hbeta : 0 ≤ beta)
    (hq : 1 < q) (hV : 0 < V)
    (hd : |d| ≤ Real.sqrt mu * V) :
    |d| ^ (2 * q) / (1 + V) ^ ((1 + beta) * q) ≤
      (Theta_beta beta) ^ q * (mu ^ q * V ^ q) := by
  have hbase : 0 < 1 + V := by linarith
  have hratio_nonneg : 0 ≤ V / (1 + V) ^ (1 + beta) :=
    div_nonneg hV.le (Real.rpow_nonneg hbase.le _)
  have htheta : V / (1 + V) ^ (1 + beta) ≤ Theta_beta beta := by
    by_cases hb0 : beta = 0
    · subst beta
      rw [Theta_beta_zero]
      norm_num [Real.rpow_one]
      exact (div_le_one hbase).2 (by linarith)
    · exact Lemma_2_5_normalized_Theta_bound
        (lt_of_le_of_ne hbeta (Ne.symm hb0)) hV
  have hratioPow :
      (V / (1 + V) ^ (1 + beta)) ^ q ≤ (Theta_beta beta) ^ q :=
    Real.rpow_le_rpow hratio_nonneg htheta (zero_lt_one.trans hq).le
  have hfactor :
      |d| ^ (2 * q) / (1 + V) ^ ((1 + beta) * q) =
        (|d| ^ (2 * q) / V ^ q) *
          (V / (1 + V) ^ (1 + beta)) ^ q := by
    rw [Real.div_rpow hV.le (Real.rpow_nonneg hbase.le _),
      ← Real.rpow_mul hbase.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hV q),
      ne_of_gt (Real.rpow_pos_of_pos hbase ((1 + beta) * q))]
  rw [hfactor]
  have hfirst := elliptic_log_weight_pointwise hmu hq hV hd
  have hmul := mul_le_mul hfirst hratioPow (Real.rpow_nonneg hratio_nonneg q)
    (mul_nonneg (Real.rpow_nonneg hmu.le q) (Real.rpow_nonneg hV.le q))
  simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
theorem intervalDomain_weighted_v_integral_lift
    {f : intervalDomain.Point → ℝ} {q : ℝ} :
    intervalDomain.integral
        (fun x => (intervalDomain.gradNorm f x) ^ (2 * q) / f x ^ q) =
      ∫ y in (0 : ℝ)..1,
        |deriv (intervalDomainLift f) y| ^ (2 * q) /
          intervalDomainLift f y ^ q := by
  change intervalDomainIntegral
      (fun x => (intervalDomainGradNorm f x) ^ (2 * q) / f x ^ q) = _
  rw [intervalDomainIntegral]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
  simp [intervalDomainLift, intervalDomainGradNorm, hy]
theorem intervalDomain_weighted_one_add_v_integral_lift
    {f : intervalDomain.Point → ℝ} {q beta : ℝ} :
    intervalDomain.integral
        (fun x => (intervalDomain.gradNorm f x) ^ (2 * q) /
          (1 + f x) ^ ((1 + beta) * q)) =
      ∫ y in (0 : ℝ)..1,
        |deriv (intervalDomainLift f) y| ^ (2 * q) /
          (1 + intervalDomainLift f y) ^ ((1 + beta) * q) := by
  change intervalDomainIntegral
      (fun x => (intervalDomainGradNorm f x) ^ (2 * q) /
        (1 + f x) ^ ((1 + beta) * q)) = _
  rw [intervalDomainIntegral]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
  simp [intervalDomainLift, intervalDomainGradNorm, hy]
theorem intervalDomain_power_integral_lift_prime
    {f : intervalDomain.Point → ℝ} {q : ℝ} :
    intervalDomain.integral (fun x => f x ^ q) =
      ∫ y in (0 : ℝ)..1, intervalDomainLift f y ^ q := by
  change intervalDomainIntegral (fun x => f x ^ q) = _
  rw [intervalDomainIntegral]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
  simp [intervalDomainLift, hy]
theorem ellipticSourceYoungConstant_pos
    (p : CM2Params) {q : ℝ} (hq : 1 < q) :
    0 < ellipticSourceYoungConstant p q := by
  simp only [ellipticSourceYoungConstant, dif_pos hq]
  exact (Classical.choose_spec
    (elliptic_source_young_exists p.hμ p.hν hq)).1
theorem ellipticSourceYoungConstant_bound
    (p : CM2Params) {q : ℝ} (hq : 1 < q) :
    ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      p.ν * A * B ^ (q - 1) ≤
        p.μ / 2 * B ^ q + ellipticSourceYoungConstant p q * A ^ q := by
  simp only [ellipticSourceYoungConstant, dif_pos hq]
  exact (Classical.choose_spec
    (elliptic_source_young_exists p.hμ p.hν hq)).2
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
    {p : CM2Params} {T q beta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hq : 1 < q) (hbeta : 0 ≤ beta) :
    WeightedGradientEstimate intervalDomain q beta p.γ
      (intervalDomainWeightedGradientConstant p q) T u v := by
  let C0 : ℝ := ellipticSourceYoungConstant p q
  have hC0 : 0 < C0 := ellipticSourceYoungConstant_pos p hq
  have hY := ellipticSourceYoungConstant_bound p hq
  let Mstar : ℝ := intervalDomainWeightedGradientConstant p q
  intro t ht0 htT
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let U : ℝ → ℝ := intervalDomainLift (u t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hVpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < V x := by
    simpa [V] using intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT
  have hVcont : ContinuousOn V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hdVcont : ContinuousOn (deriv V) (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using
      (resolverGradReal_contDiffOn_Icc hsol ht).continuousOn.congr
        (fun x hx => solution_lift_v_deriv_eq_resolverGrad_Icc hsol ht hx)
  have hlog : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |deriv V x| ≤ Real.sqrt p.μ * V x := by
    simpa [V] using intervalDomain_elliptic_log_gradient_bound hsol ht0 htT
  have hVqcont : ContinuousOn (fun x => V x ^ q) (Set.Icc (0 : ℝ) 1) :=
    hVcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hVpos x hx)))
  have hVqint : IntervalIntegrable (fun x => V x ^ q) volume 0 1 := by
    have hc : ContinuousOn (fun x => V x ^ q) (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hVqcont
    exact hc.intervalIntegrable
  have hnumcont : ContinuousOn (fun x => |deriv V x| ^ (2 * q))
      (Set.Icc (0 : ℝ) 1) := by
    exact hdVcont.abs.rpow_const (fun _ _ => Or.inr (by linarith))
  have hfirstCont : ContinuousOn
      (fun x => |deriv V x| ^ (2 * q) / V x ^ q) (Set.Icc (0 : ℝ) 1) :=
    hnumcont.div hVqcont
      (fun x hx => ne_of_gt (Real.rpow_pos_of_pos (hVpos x hx) q))
  have hfirstInt : IntervalIntegrable
      (fun x => |deriv V x| ^ (2 * q) / V x ^ q) volume 0 1 := by
    have hc : ContinuousOn (fun x => |deriv V x| ^ (2 * q) / V x ^ q)
        (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hfirstCont
    exact hc.intervalIntegrable
  have hfirstRaw :
      (∫ x in (0 : ℝ)..1, |deriv V x| ^ (2 * q) / V x ^ q) ≤
        p.μ ^ q * (∫ x in (0 : ℝ)..1, V x ^ q) := by
    calc
      (∫ x in (0 : ℝ)..1, |deriv V x| ^ (2 * q) / V x ^ q) ≤
          ∫ x in (0 : ℝ)..1, p.μ ^ q * V x ^ q :=
        intervalIntegral.integral_mono_on (by norm_num) hfirstInt
          (hVqint.const_mul (p.μ ^ q))
          (fun x hx => elliptic_log_weight_pointwise p.hμ hq (hVpos x hx) (hlog x hx))
      _ = p.μ ^ q * (∫ x in (0 : ℝ)..1, V x ^ q) := by
        rw [intervalIntegral.integral_const_mul]
  have hpower := intervalDomain_elliptic_power_estimate_of_young
    hsol ht0 htT hq hC0 hY
  have hLogBound :
      (∫ x in (0 : ℝ)..1, |deriv V x| ^ (2 * q) / V x ^ q) ≤
        Mstar * (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)) := by
    calc
      _ ≤ p.μ ^ q * (∫ x in (0 : ℝ)..1, V x ^ q) := hfirstRaw
      _ ≤ p.μ ^ q * ((2 * C0 / p.μ) *
          (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q))) :=
        mul_le_mul_of_nonneg_left (by simpa [V, U] using hpower)
          (Real.rpow_nonneg p.hμ.le q)
      _ = Mstar * (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)) := by
        dsimp [Mstar, intervalDomainWeightedGradientConstant, C0]
        ring
  have hbaseCont : ContinuousOn (fun x => 1 + V x) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.add hVcont
  have hdenCont : ContinuousOn
      (fun x => (1 + V x) ^ ((1 + beta) * q)) (Set.Icc (0 : ℝ) 1) :=
    hbaseCont.rpow_const (fun x hx => Or.inl (by
      have := hVpos x hx
      positivity))
  have hsecondCont : ContinuousOn
      (fun x => |deriv V x| ^ (2 * q) / (1 + V x) ^ ((1 + beta) * q))
      (Set.Icc (0 : ℝ) 1) :=
    hnumcont.div hdenCont (fun x hx => ne_of_gt
      (Real.rpow_pos_of_pos (by have := hVpos x hx; linarith) _))
  have hsecondInt : IntervalIntegrable
      (fun x => |deriv V x| ^ (2 * q) / (1 + V x) ^ ((1 + beta) * q))
      volume 0 1 := by
    have hc : ContinuousOn
        (fun x => |deriv V x| ^ (2 * q) / (1 + V x) ^ ((1 + beta) * q))
        (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hsecondCont
    exact hc.intervalIntegrable
  have htheta_nonneg : 0 ≤ Theta_beta beta ^ q :=
    Real.rpow_nonneg (Theta_beta_pos_of_nonneg hbeta).le _
  have hsecondRaw :
      (∫ x in (0 : ℝ)..1,
        |deriv V x| ^ (2 * q) / (1 + V x) ^ ((1 + beta) * q)) ≤
      (Theta_beta beta) ^ q *
        (p.μ ^ q * (∫ x in (0 : ℝ)..1, V x ^ q)) := by
    calc
      _ ≤ ∫ x in (0 : ℝ)..1,
          (Theta_beta beta) ^ q * (p.μ ^ q * V x ^ q) :=
        intervalIntegral.integral_mono_on (by norm_num) hsecondInt
          (by simpa [mul_assoc] using
            hVqint.const_mul ((Theta_beta beta) ^ q * p.μ ^ q))
          (fun x hx => by
            simpa [mul_assoc] using elliptic_denominator_weight_pointwise
              p.hμ hbeta hq (hVpos x hx) (hlog x hx))
      _ = (Theta_beta beta) ^ q *
          (p.μ ^ q * (∫ x in (0 : ℝ)..1, V x ^ q)) := by
        rw [show (fun x => (Theta_beta beta) ^ q * (p.μ ^ q * V x ^ q)) =
            fun x => ((Theta_beta beta) ^ q * p.μ ^ q) * V x ^ q by
              funext x; ring,
          intervalIntegral.integral_const_mul]
        ring
  have hShiftBound :
      (∫ x in (0 : ℝ)..1,
        |deriv V x| ^ (2 * q) / (1 + V x) ^ ((1 + beta) * q)) ≤
      (Theta_beta beta) ^ q * Mstar *
        (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)) := by
    calc
      _ ≤ (Theta_beta beta) ^ q *
          (p.μ ^ q * (∫ x in (0 : ℝ)..1, V x ^ q)) := hsecondRaw
      _ ≤ (Theta_beta beta) ^ q *
          (p.μ ^ q * ((2 * C0 / p.μ) *
            (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by simpa [V, U] using hpower)
            (Real.rpow_nonneg p.hμ.le q)) htheta_nonneg
      _ = (Theta_beta beta) ^ q * Mstar *
          (∫ x in (0 : ℝ)..1, U x ^ (p.γ * q)) := by
        dsimp [Mstar, intervalDomainWeightedGradientConstant, C0]
        ring
  constructor
  · rw [intervalDomain_weighted_v_integral_lift,
      intervalDomain_power_integral_lift_prime]
    simpa [V, U] using hLogBound
  · rw [intervalDomain_weighted_one_add_v_integral_lift,
      intervalDomain_power_integral_lift_prime]
    simpa [V, U] using hShiftBound
