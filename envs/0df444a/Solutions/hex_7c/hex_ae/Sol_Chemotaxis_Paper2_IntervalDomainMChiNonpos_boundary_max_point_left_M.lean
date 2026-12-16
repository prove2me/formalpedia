-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainMChiNonpos.boundary_max_point_left_M
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:24:49.460017+00:00
-- url     : https://prove2.me/submissions/00e69f3e-4a30-40d3-8538-68f6331899d5

import Definitions.hex_14.hex_c7.Def_Chemotaxis_Paper2_IntervalDomainMChemDivBoundaryLimit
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
import Theorems.hex_f1.hex_82.Thm_Chemotaxis_MinPersistenceAtoms_elliptic_sup_bound

set_option maxSynthPendingDepth 3

section
open Set Filter Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
/-- **Boundary (left) second-derivative test.**  A right-boundary minimum with
vanishing Neumann right-limit forces a nonnegative `w''` right-limit. -/
theorem boundary_min_deriv2_rlimit_nonneg
    {w : ℝ → ℝ} {η V : ℝ} (hη : 0 < η)
    (hwcont : ContinuousWithinAt w (Set.Ici 0) 0)
    (hmin : ∀ x ∈ Set.Ioo (0 : ℝ) η, w 0 ≤ w x)
    (hd1 : ∀ x ∈ Set.Ioo (0 : ℝ) η, HasDerivAt w (deriv w x) x)
    (hd2 : ∀ x ∈ Set.Ioo (0 : ℝ) η, HasDerivAt (deriv w) (deriv (deriv w) x) x)
    (hw'lim : Tendsto (deriv w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hw''lim : Tendsto (deriv (deriv w)) (nhdsWithin 0 (Set.Ioi 0)) (nhds V)) :
    0 ≤ V := by
  by_contra hV
  push Not at hV
  -- A right-neighbourhood `(0,δ)` where `w'' < V/2 < 0`.
  have hVhalf : V / 2 < 0 := by linarith
  have hev : ∀ᶠ x in nhdsWithin 0 (Set.Ioi 0), deriv (deriv w) x < V / 2 :=
    hw''lim.eventually_lt_const (by linarith)
  obtain ⟨δ, hδ_mem, hδ_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Filter.inter_mem hev (Ioo_mem_nhdsGT hη))
  have hδ_pos : 0 < δ := hδ_mem
  have hw''neg : ∀ x ∈ Set.Ioo (0:ℝ) δ, deriv (deriv w) x < 0 := fun x hx =>
    lt_trans (hδ_sub hx).1 hVhalf
  have hsubη : Set.Ioo (0:ℝ) δ ⊆ Set.Ioo (0:ℝ) η := fun x hx => (hδ_sub hx).2
  -- `w'` is antitone on `(0,δ)` (`w'' ≤ 0`).
  have hw'_anti : AntitoneOn (deriv w) (Set.Ioo (0:ℝ) δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) ?_ ?_ ?_
    · exact fun x hx => ((hd2 x (hsubη hx)).continuousAt).continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hd2 x (hsubη hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hd2 x (hsubη hx)).deriv]
      exact (hw''neg x hx).le
  -- Hence `w' ≤ 0` on `(0,δ)` (antitone with right-limit `0`).
  have hw'_nonpos : ∀ x ∈ Set.Ioo (0:ℝ) δ, deriv w x ≤ 0 := by
    intro x hx
    refine ge_of_tendsto hw'lim ?_
    filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
    exact hw'_anti ⟨hy.1, lt_trans hy.2 hx.2⟩ hx (le_of_lt hy.2)
  -- Hence `w` is antitone on `(0,δ)`.
  have hw_anti : AntitoneOn w (Set.Ioo (0:ℝ) δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) ?_ ?_ ?_
    · exact fun x hx => ((hd1 x (hsubη hx)).continuousAt).continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hd1 x (hsubη hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact hw'_nonpos x hx
  -- `w(x) ≤ w(0)` (antitone with right-limit `w(0)`); with `hmin`, `w(x)=w(0)`.
  have hw_le : ∀ x ∈ Set.Ioo (0:ℝ) δ, w x ≤ w 0 := by
    intro x hx
    have hcont0 : Tendsto w (nhdsWithin 0 (Set.Ioi 0)) (nhds (w 0)) :=
      hwcont.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    refine ge_of_tendsto hcont0 ?_
    filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
    exact hw_anti ⟨hy.1, lt_trans hy.2 hx.2⟩ hx (le_of_lt hy.2)
  have hw_const : ∀ x ∈ Set.Ioo (0:ℝ) δ, w x = w 0 := fun x hx =>
    le_antisymm (hw_le x hx) (hmin x (hsubη hx))
  -- `w ≡ w 0` on the open `(0,δ)` ⇒ `w'' = 0` there ⇒ contradiction.
  set x₀ : ℝ := δ / 2 with hx₀_def
  have hx₀_mem : x₀ ∈ Set.Ioo (0:ℝ) δ := ⟨by positivity, by simp only [hx₀_def]; linarith⟩
  have hev_const : w =ᶠ[nhds x₀] (fun _ => w 0) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx₀_mem)
      (fun y hy => hw_const y hy)
  have hderiv0 : deriv w =ᶠ[nhds x₀] (fun _ => (0:ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀_mem] with y hy
    have : w =ᶠ[nhds y] (fun _ => w 0) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy)
        (fun z hz => hw_const z hz)
    rw [this.deriv_eq]; exact deriv_const y (w 0)
  have hd2_zero : deriv (deriv w) x₀ = 0 := by
    rw [hderiv0.deriv_eq]; exact deriv_const x₀ 0
  exact absurd hd2_zero (ne_of_lt (hw''neg x₀ hx₀_mem))
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology
open Chemotaxis.MinPersistenceAtoms (elliptic_sup_bound contDiffOn_two_hasDerivAt_pair)
noncomputable section
namespace Chemotaxis.MaxPrincipleAtoms
/-- **Flux coefficient `≤ 0` when `v_xx ≤ 0`.**  Both summands of the
critical-point flux coefficient `G = −β(1+v)^{−β−1}v_x² + (1+v)^{−β}v_xx`
are nonpositive: the first because `β, (1+v)^{−β−1}, v_x² ≥ 0`, the second
because `(1+v)^{−β} > 0` and `v_xx ≤ 0`. -/
theorem flux_coeff_nonpos
    {β v vx vxx : ℝ} (hβ : 0 ≤ β) (hv_nn : 0 ≤ v) (hvxx : vxx ≤ 0) :
    -β * (1 + v) ^ (-β - 1) * vx ^ 2 + (1 + v) ^ (-β) * vxx ≤ 0 := by
  have hpos : (0:ℝ) < 1 + v := by linarith
  have ht1 : -β * (1 + v) ^ (-β - 1) * vx ^ 2 ≤ 0 := by
    have h1 : 0 ≤ β * ((1 + v) ^ (-β - 1) * vx ^ 2) :=
      mul_nonneg hβ (mul_nonneg (Real.rpow_pos_of_pos hpos _).le (sq_nonneg vx))
    have heq : -β * (1 + v) ^ (-β - 1) * vx ^ 2
        = -(β * ((1 + v) ^ (-β - 1) * vx ^ 2)) := by ring
    rw [heq]; linarith
  have ht2 : (1 + v) ^ (-β) * vxx ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hpos _).le hvxx
  linarith
end Chemotaxis.MaxPrincipleAtoms
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Chemotaxis.MaxPrincipleAtoms
open Chemotaxis.MinPersistenceAtoms
open Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper2.Lemma31Closure
/-- **Boundary (left) maximum 2nd-derivative test.**  Dual of
`boundary_min_deriv2_rlimit_nonneg` via `w ↦ −w`: a left-boundary maximum with
vanishing Neumann right-limit forces a nonpositive `w''` right-limit. -/
theorem boundary_max_deriv2_rlimit_nonpos
    {w : ℝ → ℝ} {η V : ℝ} (hη : 0 < η)
    (hwcont : ContinuousWithinAt w (Set.Ici 0) 0)
    (hmax : ∀ x ∈ Set.Ioo (0 : ℝ) η, w x ≤ w 0)
    (hd1 : ∀ x ∈ Set.Ioo (0 : ℝ) η, HasDerivAt w (deriv w x) x)
    (hd2 : ∀ x ∈ Set.Ioo (0 : ℝ) η, HasDerivAt (deriv w) (deriv (deriv w) x) x)
    (hw'lim : Tendsto (deriv w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hw''lim : Tendsto (deriv (deriv w)) (nhdsWithin 0 (Set.Ioi 0)) (nhds V)) :
    V ≤ 0 := by
  -- `deriv (fun y => -w y) = -deriv w` (function-level neg, matching `HasDerivAt.neg`).
  have hd1neg : deriv (fun y => -w y) = -deriv w := by
    funext y; exact deriv.neg
  have hd2neg : deriv (deriv (fun y => -w y)) = -deriv (deriv w) := by
    rw [hd1neg]; funext y; exact deriv.neg
  have key : 0 ≤ -V := by
    refine boundary_min_deriv2_rlimit_nonneg (w := fun y => -w y) (η := η) (V := -V)
      hη hwcont.neg (fun x hx => neg_le_neg (hmax x hx)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [hd1neg]; exact (hd1 x hx).neg
    · intro x hx
      rw [hd1neg, ((hd2 x hx).neg).deriv]; exact (hd2 x hx).neg
    · rw [hd1neg]
      have hsimpa := hw'lim.neg
      first
        | exact hsimpa
        | (have hsimpa := hsimpa; simp only [neg_zero] at hsimpa ⊢; exact hsimpa)
    · rw [hd2neg]
      exact hw''lim.neg
  linarith
end Chemotaxis.Paper2.Lemma31Closure
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology
open Chemotaxis.MaxPrincipleAtoms Chemotaxis.MinPersistenceAtoms
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
open Set
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMChiNonpos
 theorem lift_eq_interior (f : intervalDomainPoint → ℝ)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainLift f y = f ⟨y, Set.Ioo_subset_Icc_self hy⟩ := by
  rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hy)]
 theorem physicalRep_nonpos_at_neumann_argmax
    {p : CM2Params} {T t e : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (he : e ∈ Set.Icc (0 : ℝ) 1)
    (hdu : deriv (intervalDomainLift (u t)) e = 0)
    (hmaxlift : ∀ y, intervalDomainLift (u t) y ≤
      intervalDomainLift (u t) e) :
    classicalChemDivMPhysicalRep p u v t e ≤ 0 := by
  have htmem : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  obtain ⟨hC2, _, _, hNeu, hClosed, _, _⟩ := hsol.regularity
  have hv_c2 : ContDiffOn ℝ 2 (intervalDomainLift (v t))
      (Set.Ioo (0 : ℝ) 1) := (hC2 t htmem).2
  have hv_cont : ContinuousOn (intervalDomainLift (v t))
      (Set.Icc (0 : ℝ) 1) := (hClosed t htmem).2.1.continuousOn
  have hNeu0 : Tendsto (deriv (intervalDomainLift (v t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := (hNeu t htmem).2.1
  have hNeu1 : Tendsto (deriv (intervalDomainLift (v t)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := (hNeu t htmem).2.2
  have hUe_nonneg : 0 ≤ intervalDomainLift (u t) e := by
    simpa [intervalDomainLift, he] using
      (hsol.u_pos_prime (x := (⟨e, he⟩ : intervalDomainPoint)) ht0 htT).le
  have hVnn : 0 ≤ intervalDomainLift (v t) e := by
    simpa [intervalDomainLift, he] using
      hsol.v_nonneg (x := (⟨e, he⟩ : intervalDomainPoint)) ht0 htT
  have hPDE_v : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (intervalDomainLift (v t))) y =
        p.μ * intervalDomainLift (v t) y -
          p.ν * intervalDomainLift (u t) y ^ p.γ := by
    intro y hy
    have hpv := hsol.pde_v ht0 htT
      (show (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) ∈
        intervalDomainM.inside from hy)
    rw [lift_eq_interior (v t) hy, lift_eq_interior (u t) hy]
    have hlap : intervalDomainM.laplacian (v t)
        (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) =
          deriv (deriv (intervalDomainLift (v t))) y := rfl
    rw [hlap] at hpv
    linarith [hpv]
  set B : ℝ := p.ν * intervalDomainLift (u t) e ^ p.γ with hBdef
  have hd1 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (intervalDomainLift (v t)) y := by
    intro y hy
    exact (hv_c2.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds hy)
  have hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (deriv (intervalDomainLift (v t))) y := by
    intro y hy
    exact ((contDiffOn_two_hasDerivAt_pair isOpen_Ioo hv_c2 hy).2).differentiableAt
  have hSrc : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      |p.ν * intervalDomainLift (u t) y ^ p.γ| ≤ B := by
    intro y hy
    have huy_nn : 0 ≤ intervalDomainLift (u t) y := by
      rw [lift_eq_interior (u t) hy]
      exact (hsol.u_pos_prime ht0 htT).le
    have hpow : intervalDomainLift (u t) y ^ p.γ ≤
        intervalDomainLift (u t) e ^ p.γ :=
      Real.rpow_le_rpow huy_nn (hmaxlift y) p.hγ.le
    have hnn : 0 ≤ p.ν * intervalDomainLift (u t) y ^ p.γ :=
      mul_nonneg p.hν.le (Real.rpow_nonneg huy_nn _)
    rw [abs_of_nonneg hnn, hBdef]
    exact mul_le_mul_of_nonneg_left hpow p.hν.le
  have hv_bound := elliptic_sup_bound (w := intervalDomainLift (v t))
    (Src := fun y => p.ν * intervalDomainLift (u t) y ^ p.γ)
    (μ := p.μ) (B := B) p.hμ hv_cont hd1 hd2 hPDE_v hSrc hNeu0 hNeu1
  have hμv : p.μ * intervalDomainLift (v t) e ≤ B := by
    have he_bound := hv_bound e he
    rw [mul_comm]
    exact (le_div_iff₀ p.hμ).mp he_bound
  have hreact : p.μ * intervalDomainLift (v t) e -
      p.ν * intervalDomainLift (u t) e ^ p.γ ≤ 0 := by
    rw [← hBdef]
    linarith
  have hG := flux_coeff_nonpos (β := p.β)
    (v := intervalDomainLift (v t) e)
    (vx := deriv (intervalDomainLift (v t)) e)
    (vxx := p.μ * intervalDomainLift (v t) e -
      p.ν * intervalDomainLift (u t) e ^ p.γ)
    p.hβ hVnn hreact
  have hrep : classicalChemDivMPhysicalRep p u v t e =
      intervalDomainLift (u t) e ^ p.m *
        (-p.β * (1 + intervalDomainLift (v t) e) ^ (-p.β - 1) *
            deriv (intervalDomainLift (v t)) e ^ 2 +
          (1 + intervalDomainLift (v t) e) ^ (-p.β) *
            (p.μ * intervalDomainLift (v t) e -
              p.ν * intervalDomainLift (u t) e ^ p.γ)) := by
    simp only [classicalChemDivMPhysicalRep]
    rw [hdu]
    ring
  rw [hrep]
  exact mul_nonpos_of_nonneg_of_nonpos
    (Real.rpow_nonneg hUe_nonneg _) hG
end Chemotaxis.Paper2.IntervalDomainMChiNonpos
end
end

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology
open Chemotaxis.MaxPrincipleAtoms Chemotaxis.MinPersistenceAtoms
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
open Set
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainMChiNonpos

theorem solution
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hχ : p.χ₀ ≤ 0)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hmaxlift : ∀ y, intervalDomainLift (u t) y ≤
      intervalDomainLift (u t) 0) :
    deriv (fun r => intervalDomainLift (u r) 0) t ≤
      intervalDomainLift (u t) 0 *
        (p.a - p.b * intervalDomainLift (u t) 0 ^ p.α) := by
  have htmem : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  obtain ⟨hC2, _, _, hNeu, hClosed, hJDt, _⟩ := hsol.regularity
  set U : ℝ → ℝ := intervalDomainLift (u t) with hU_def
  have hu_c2 : ContDiffOn ℝ 2 U (Set.Ioo (0 : ℝ) 1) :=
    (hC2 t htmem).1
  have hu_cont : ContinuousOn U (Set.Icc (0 : ℝ) 1) :=
    (hClosed t htmem).1.1.continuousOn
  have hNeuU0 : Tendsto (deriv U) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (hNeu t htmem).1.1
  have hdu0 : deriv U 0 = 0 := (hClosed t htmem).1.2.1
  have h0Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h01 : (0 : ℝ) < 1 := by norm_num
  set G : ℝ → ℝ := fun x =>
    deriv (fun r => intervalDomainLift (u r) x) t with hG_def
  set R : ℝ → ℝ := fun x =>
    U x * (p.a - p.b * U x ^ p.α) with hR_def
  set Cfun : ℝ → ℝ :=
    boundaryChemDivMReal p (u t) (v t) with hCfun_def
  have hfilter : nhdsWithin (0 : ℝ) (Set.Ioo 0 1) =
      nhdsWithin 0 (Set.Ioi 0) := nhdsWithin_Ioo_eq_nhdsGT h01
  have hG_lim : Tendsto G (nhdsWithin 0 (Set.Ioi 0)) (nhds (G 0)) := by
    have hmaps : Set.MapsTo (fun w => (t, w)) (Set.Icc (0 : ℝ) 1)
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
      fun w hw => ⟨htmem, hw⟩
    have hcomp : ContinuousOn G (Set.Icc (0 : ℝ) 1) :=
      hJDt.1.comp (Continuous.continuousOn
        (by fun_prop : Continuous fun w : ℝ => (t, w))) hmaps
    rw [← hfilter]
    exact (hcomp 0 h0Icc).mono_left
      (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
  have hR_lim : Tendsto R (nhdsWithin 0 (Set.Ioi 0)) (nhds (R 0)) := by
    have hRcont : ContinuousOn R (Set.Icc (0 : ℝ) 1) :=
      hu_cont.mul (continuousOn_const.sub (continuousOn_const.mul
        (hu_cont.rpow_const (fun _ _ => Or.inr p.hα.le))))
    rw [← hfilter]
    exact (hRcont 0 h0Icc).mono_left
      (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
  have hUxx_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv U) x = G x - R x + p.χ₀ * Cfun x := by
    intro x hx
    have hpu := hsol.pde_u ht0 htT
      (show (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomainPoint) ∈
        intervalDomainM.inside from hx)
    have e_td : intervalDomainM.timeDeriv u t
        ⟨x, Set.Ioo_subset_Icc_self hx⟩ = G x := by
      change deriv (fun r => u r ⟨x, Set.Ioo_subset_Icc_self hx⟩) t = G x
      simp only [hG_def]
      congr 1
      funext r
      rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hx)]
    have e_lap : intervalDomainM.laplacian (u t)
        ⟨x, Set.Ioo_subset_Icc_self hx⟩ = deriv (deriv U) x := rfl
    have e_cd : intervalDomainM.chemotaxisDiv p (u t) (v t)
        ⟨x, Set.Ioo_subset_Icc_self hx⟩ = Cfun x := by
      change intervalDomainChemotaxisDivM p (u t) (v t)
        ⟨x, Set.Ioo_subset_Icc_self hx⟩ = Cfun x
      simp [hCfun_def, boundaryChemDivMReal, Set.Ioo_subset_Icc_self hx]
    have e_u : u t (⟨x, Set.Ioo_subset_Icc_self hx⟩ :
        intervalDomainPoint) = U x := by
      rw [hU_def, intervalDomainLift,
        dif_pos (Set.Ioo_subset_Icc_self hx)]
    rw [e_td, e_lap, e_cd, e_u] at hpu
    rw [hR_def]
    linarith
  set CL : ℝ := classicalChemDivMPhysicalRep p u v t 0 with hCL_def
  have hC_lim : Tendsto Cfun (nhdsWithin 0 (Set.Ioi 0)) (nhds CL) := by
    have hcont := classicalChemDivMPhysicalRep_continuousOn_Icc
      hsol ht0 htT
    have hlim : Tendsto (classicalChemDivMPhysicalRep p u v t)
        (nhdsWithin (0 : ℝ) (Set.Ioo (0 : ℝ) 1))
        (nhds (classicalChemDivMPhysicalRep p u v t 0)) :=
      (hcont 0 h0Icc).mono_left
        (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
    have heq : (fun y => boundaryChemDivMReal p (u t) (v t) y) =ᶠ[
        nhdsWithin (0 : ℝ) (Set.Ioo (0 : ℝ) 1)]
          classicalChemDivMPhysicalRep p u v t := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [boundaryChemDivMReal,
        dif_pos (Set.Ioo_subset_Icc_self hy)]
      exact intervalDomainMChemotaxisDiv_eq_physicalRep_interior
        hsol ht0 htT hy
    have hlim' := Filter.Tendsto.congr' heq.symm hlim
    rw [hfilter] at hlim'
    simpa [hCfun_def, hCL_def] using hlim'
  have hCL_nonpos : CL ≤ 0 := by
    rw [hCL_def]
    exact physicalRep_nonpos_at_neumann_argmax hsol ht0 htT h0Icc
      hdu0 hmaxlift
  set Vlim : ℝ := G 0 - R 0 + p.χ₀ * CL with hVlim_def
  have hUxx_lim : Tendsto (deriv (deriv U))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Vlim) := by
    refine ((hG_lim.sub hR_lim).add (hC_lim.const_mul p.χ₀)).congr' ?_
    rw [← hfilter]
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hUxx_eq x hx).symm
  have hwcont : ContinuousWithinAt U (Set.Ici 0) 0 := by
    refine (hu_cont 0 h0Icc).mono_of_mem_nhdsWithin ?_
    have hIcc_eq : Set.Icc (0 : ℝ) 1 =
        Set.Ici (0 : ℝ) ∩ Set.Iic 1 := by
      ext z
      simp [Set.mem_Icc, Set.mem_Ici, Set.mem_Iic]
    rw [hIcc_eq]
    exact Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h01))
  have hd1U : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt U (deriv U x) x :=
    fun x hx => (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hu_c2 hx).1
  have hd2U : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (deriv U) (deriv (deriv U) x) x :=
    fun x hx => (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hu_c2 hx).2
  have hVlim_nonpos : Vlim ≤ 0 :=
    Chemotaxis.Paper2.Lemma31Closure.boundary_max_deriv2_rlimit_nonpos
      h01 hwcont (fun x hx => hmaxlift x) hd1U hd2U hNeuU0 hUxx_lim
  have hkey : 0 ≤ p.χ₀ * CL := by
    rw [← neg_mul_neg]
    exact mul_nonneg (neg_nonneg.2 hχ) (neg_nonneg.2 hCL_nonpos)
  have hG0 : G 0 = Vlim + R 0 - p.χ₀ * CL := by
    rw [hVlim_def]
    ring
  have hfinal : G 0 ≤ R 0 := by
    rw [hG0]
    linarith
  change G 0 ≤ U 0 * (p.a - p.b * U 0 ^ p.α)
  calc
    G 0 ≤ R 0 := hfinal
    _ = U 0 * (p.a - p.b * U 0 ^ p.α) := by simp only [hR_def]
