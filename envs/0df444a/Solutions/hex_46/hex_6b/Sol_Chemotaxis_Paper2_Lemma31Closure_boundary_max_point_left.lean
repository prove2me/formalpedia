-- Prove2me | solution 1 for Chemotaxis.Paper2.Lemma31Closure.boundary_max_point_left
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:06:55.571292+00:00
-- url     : https://prove2.me/submissions/0ed3ed6e-3cac-4e69-a9e7-ce8cb00acb52

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_2a.hex_b0.Def_Chemotaxis_Paper2_IntervalDomainFluxIntegrandDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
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

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms
open Set Filter Topology
open Chemotaxis
open Chemotaxis.Paper2.Lemma31Closure

theorem solution
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hχ : p.χ₀ ≤ 0)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hmaxlift : ∀ y, intervalDomainLift (u t) y ≤ intervalDomainLift (u t) 0) :
    deriv (fun r => intervalDomainLift (u r) 0) t
      ≤ intervalDomainLift (u t) 0
        * (p.a - p.b * (intervalDomainLift (u t) 0) ^ p.α) := by
  have htmem : t ∈ Set.Ioo (0:ℝ) T := ⟨ht0, htT⟩
  obtain ⟨hC2, _, _, hNeu, hClosed, hJDt, _⟩ := hsol.regularity
  set U : ℝ → ℝ := intervalDomainLift (u t) with hU_def
  set Vv : ℝ → ℝ := intervalDomainLift (v t) with hVv_def
  have hu_c2 : ContDiffOn ℝ 2 U (Set.Ioo (0:ℝ) 1) := (hC2 t htmem).1
  have hv_c2 : ContDiffOn ℝ 2 Vv (Set.Ioo (0:ℝ) 1) := (hC2 t htmem).2
  have hu_cont_Icc : ContinuousOn U (Set.Icc (0:ℝ) 1) := (hClosed t htmem).1.1.continuousOn
  have hv_cont_Icc : ContinuousOn Vv (Set.Icc (0:ℝ) 1) := (hClosed t htmem).2.1.continuousOn
  have hNeuU0 : Tendsto (deriv U) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := (hNeu t htmem).1.1
  have hNeuV0 : Tendsto (deriv Vv) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := (hNeu t htmem).2.1
  have hNeuV1 : Tendsto (deriv Vv) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := (hNeu t htmem).2.2
  have h0Icc : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h01 : (0:ℝ) < 1 := by norm_num
  -- Positivity / nonnegativity.
  have hu_pos : ∀ y, 0 < u t y := fun y => hsol.u_pos_prime ht0 htT
  have hU0_pos : 0 < U 0 := by
    rw [hU_def, intervalDomainLift, dif_pos h0Icc]; exact hu_pos _
  have hv_nn : ∀ y, 0 ≤ Vv y := by
    intro y; rw [hVv_def]; unfold intervalDomainLift; split_ifs with hy
    · exact hsol.v_nonneg ht0 htT
    · exact le_refl 0
  have hpos_v : ∀ y, (0:ℝ) < 1 + Vv y := fun y => by linarith [hv_nn y]
  have hU_le : ∀ y ∈ Set.Ioo (0:ℝ) 1, U y ≤ U 0 := fun y _ => hmaxlift y
  have hU_nonneg : ∀ y, 0 ≤ U y := by
    intro y; rw [hU_def]; unfold intervalDomainLift; split_ifs with hy
    · exact (hsol.u_pos_prime ht0 htT).le
    · exact le_refl 0
  -- Field notation matching `hbdry_left_chi0`.
  set G : ℝ → ℝ := fun x => deriv (fun r => intervalDomainLift (u r) x) t with hG_def
  set R : ℝ → ℝ := fun x => U x * (p.a - p.b * (U x) ^ p.α) with hR_def
  set Cfun : ℝ → ℝ :=
    fun x => deriv (fun y => U y * deriv Vv y / (1 + Vv y) ^ p.β) x with hCfun_def
  have hfilter : nhdsWithin (0:ℝ) (Set.Ioo 0 1) = nhdsWithin 0 (Set.Ioi 0) :=
    nhdsWithin_Ioo_eq_nhdsGT h01
  -- `G` continuous at `0` along `0⁺` (conjunct 6, u-part).
  have hG_lim : Tendsto G (nhdsWithin 0 (Set.Ioi 0)) (nhds (G 0)) := by
    have hmaps : Set.MapsTo (fun w => (t, w)) (Set.Icc (0:ℝ) 1)
        (Set.Ioo (0:ℝ) T ×ˢ Set.Icc (0:ℝ) 1) := fun w hw => ⟨htmem, hw⟩
    have hcomp : ContinuousOn G (Set.Icc (0:ℝ) 1) :=
      hJDt.1.comp (Continuous.continuousOn
        (by fun_prop : Continuous fun w : ℝ => (t, w))) hmaps
    rw [← hfilter]
    exact (hcomp 0 h0Icc).mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
  -- reaction `R` continuous at `0` along `0⁺`.
  have hR_lim : Tendsto R (nhdsWithin 0 (Set.Ioi 0)) (nhds (R 0)) := by
    have hRcontOn : ContinuousOn R (Set.Icc (0:ℝ) 1) :=
      hu_cont_Icc.mul (continuousOn_const.sub (continuousOn_const.mul
        (hu_cont_Icc.rpow_const (fun x _ => Or.inr p.hα.le))))
    rw [← hfilter]
    exact (hRcontOn 0 h0Icc).mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
  -- Interior PDE: `u_xx = G − R + χ₀·C` on `(0,1)`.
  have hUxx_eq : ∀ x ∈ Set.Ioo (0:ℝ) 1,
      deriv (deriv U) x = G x - R x + p.χ₀ * Cfun x := by
    intro x hx
    have hmem : (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomainPoint)
        ∈ intervalDomain.inside := hx
    have hpu := hsol.pde_u ht0 htT hmem
    have e_td : intervalDomain.timeDeriv u t ⟨x, Set.Ioo_subset_Icc_self hx⟩ = G x := by
      change deriv (fun r => u r ⟨x, Set.Ioo_subset_Icc_self hx⟩) t = G x
      simp only [hG_def]; congr 1; funext r
      rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hx)]
    have e_lap : intervalDomain.laplacian (u t)
        ⟨x, Set.Ioo_subset_Icc_self hx⟩ = deriv (deriv U) x := rfl
    have e_cd : intervalDomain.chemotaxisDiv p (u t) (v t)
        ⟨x, Set.Ioo_subset_Icc_self hx⟩ = Cfun x := rfl
    have e_u : u t (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomainPoint) = U x := by
      rw [hU_def, intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hx)]
    rw [e_td, e_lap, e_cd, e_u] at hpu
    rw [hR_def]; linarith [hpu]
  -- Elliptic relation `v_xx = μ v − ν u^γ` on `(0,1)`.
  have hPDE_v : ∀ y ∈ Set.Ioo (0:ℝ) 1,
      deriv (deriv Vv) y = p.μ * Vv y - p.ν * (U y) ^ p.γ := by
    intro y hy
    have hxy : (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint)
        ∈ intervalDomain.inside := hy
    have hpv := hsol.pde_v ht0 htT hxy
    have e_lap : intervalDomain.laplacian (v t)
        ⟨y, Set.Ioo_subset_Icc_self hy⟩ = deriv (deriv Vv) y := rfl
    have e_u : u t (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) = U y := by
      rw [hU_def, intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hy)]
    have e_v : v t (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) = Vv y := by
      rw [hVv_def, intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hy)]
    rw [e_lap, e_u, e_v] at hpv
    linarith [hpv]
  -- Elliptic sup bound at `0`: `μ·v(0) ≤ ν·u(0)^γ`.
  set B : ℝ := p.ν * (U 0) ^ p.γ with hBdef
  have hd1V : ∀ y ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ Vv y := by
    intro y hy
    exact (hv_c2.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hy)
  have hd2V : ∀ y ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ (deriv Vv) y := by
    intro y hy
    exact ((contDiffOn_two_hasDerivAt_pair isOpen_Ioo hv_c2 hy).2).differentiableAt
  have hSrc : ∀ y ∈ Set.Ioo (0:ℝ) 1, |p.ν * (U y) ^ p.γ| ≤ B := by
    intro y hy
    have hpow : (U y) ^ p.γ ≤ (U 0) ^ p.γ :=
      Real.rpow_le_rpow (hU_nonneg y) (hU_le y hy) p.hγ.le
    have hnn : 0 ≤ p.ν * (U y) ^ p.γ :=
      mul_nonneg p.hν.le (Real.rpow_nonneg (hU_nonneg y) _)
    rw [abs_of_nonneg hnn, hBdef]
    exact mul_le_mul_of_nonneg_left hpow p.hν.le
  have hv_bound := elliptic_sup_bound (w := Vv)
    (Src := fun y => p.ν * (U y) ^ p.γ) (μ := p.μ) (B := B) p.hμ hv_cont_Icc hd1V hd2V
    (by intro y hy; rw [hPDE_v y hy]) hSrc hNeuV0 hNeuV1
  have hμv0 : p.μ * Vv 0 ≤ B := by
    have := hv_bound 0 h0Icc
    rw [le_div_iff₀ p.hμ] at this; rw [mul_comm]; exact this
  -- The chemotaxis-divergence right-limit `CL`, and `CL ≤ 0`.
  set CL : ℝ :=
    0 * (0 * (1 + Vv 0) ^ (-p.β)) + U 0 *
      (-p.β * (1 + Vv 0) ^ (-p.β - 1) * (0:ℝ) ^ 2
        + (1 + Vv 0) ^ (-p.β) * (p.μ * Vv 0 - p.ν * (U 0) ^ p.γ)) with hCL_def
  -- Per-point expansion of the chemotaxis divergence on `(0,1)` (general,
  -- non-critical), with `v_xx` substituted from the elliptic PDE.
  have hCexpr : ∀ x ∈ Set.Ioo (0:ℝ) 1, Cfun x =
      deriv U x * (deriv Vv x * (1 + Vv x) ^ (-p.β))
        + U x * (-p.β * (1 + Vv x) ^ (-p.β - 1) * (deriv Vv x) ^ 2
          + (1 + Vv x) ^ (-p.β) * (p.μ * Vv x - p.ν * (U x) ^ p.γ)) := by
    intro x hx
    have hUx : HasDerivAt U (deriv U x) x :=
      (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hu_c2 hx).1
    have hVx : HasDerivAt Vv (deriv Vv x) x :=
      (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hv_c2 hx).1
    have hVxx : HasDerivAt (deriv Vv) (deriv (deriv Vv) x) x :=
      (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hv_c2 hx).2
    have hP' : HasDerivAt (fun y => deriv Vv y * (1 + Vv y) ^ (-p.β))
        (-p.β * (1 + Vv x) ^ (-p.β - 1) * (deriv Vv x) ^ 2
          + (1 + Vv x) ^ (-p.β) * (deriv (deriv Vv) x)) x :=
      flux_integrand_hasDerivAt hVx hVxx (hpos_v x)
    have hFeq2 : (fun y => U y * deriv Vv y / (1 + Vv y) ^ p.β)
        = (fun y => U y * (deriv Vv y * (1 + Vv y) ^ (-p.β))) := by
      funext y
      rw [mul_div_assoc, Real.rpow_neg (hpos_v y).le, div_eq_mul_inv]
    have hmul := hUx.mul hP'
    have hCfx : Cfun x = deriv U x * (deriv Vv x * (1 + Vv x) ^ (-p.β))
        + U x * (-p.β * (1 + Vv x) ^ (-p.β - 1) * (deriv Vv x) ^ 2
          + (1 + Vv x) ^ (-p.β) * (deriv (deriv Vv) x)) := by
      simp only [hCfun_def]
      rw [hFeq2]; exact hmul.deriv
    rw [hCfx, hPDE_v x hx]
  -- Continuity limits along `0⁺`.
  have hU0L : Tendsto U (nhdsWithin 0 (Set.Ioi 0)) (nhds (U 0)) := by
    have h := (hu_cont_Icc 0 h0Icc).mono_left
      (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
    rwa [hfilter] at h
  have hVv0L : Tendsto Vv (nhdsWithin 0 (Set.Ioi 0)) (nhds (Vv 0)) := by
    have h := (hv_cont_Icc 0 h0Icc).mono_left
      (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
    rwa [hfilter] at h
  have h1Vv0L : Tendsto (fun x => 1 + Vv x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 + Vv 0)) := hVv0L.const_add 1
  have hrpb : Tendsto (fun x => (1 + Vv x) ^ (-p.β)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 + Vv 0) ^ (-p.β))) := h1Vv0L.rpow_const (Or.inl (ne_of_gt (hpos_v 0)))
  have hrpb1 : Tendsto (fun x => (1 + Vv x) ^ (-p.β - 1)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 + Vv 0) ^ (-p.β - 1))) := h1Vv0L.rpow_const (Or.inl (ne_of_gt (hpos_v 0)))
  have hUg : Tendsto (fun x => (U x) ^ p.γ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((U 0) ^ p.γ)) := hU0L.rpow_const (Or.inl (ne_of_gt hU0_pos))
  have hexpr : Tendsto
      (fun x => deriv U x * (deriv Vv x * (1 + Vv x) ^ (-p.β))
        + U x * (-p.β * (1 + Vv x) ^ (-p.β - 1) * (deriv Vv x) ^ 2
          + (1 + Vv x) ^ (-p.β) * (p.μ * Vv x - p.ν * (U x) ^ p.γ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds CL) := by
    have t1 := hNeuU0.mul (hNeuV0.mul hrpb)
    have t2i1 := ((tendsto_const_nhds (x := -p.β)).mul hrpb1).mul (hNeuV0.pow 2)
    have t2i2 := hrpb.mul ((hVv0L.const_mul p.μ).sub (hUg.const_mul p.ν))
    have t2 := hU0L.mul (t2i1.add t2i2)
    have hsum := t1.add t2
    rw [hCL_def]
    exact hsum
  have hC_lim : Tendsto Cfun (nhdsWithin 0 (Set.Ioi 0)) (nhds CL) := by
    refine hexpr.congr' ?_
    rw [← hfilter]
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hCexpr x hx).symm
  have hCL_nonpos : CL ≤ 0 := by
    have hcpos : (0:ℝ) < (1 + Vv 0) ^ (-p.β) := Real.rpow_pos_of_pos (hpos_v 0) _
    have hfac : p.μ * Vv 0 - p.ν * (U 0) ^ p.γ ≤ 0 := by rw [hBdef] at hμv0; linarith
    rw [hCL_def]
    have e2 : ((0:ℝ) ^ 2) = 0 := by norm_num
    rw [e2]
    have h2 : 0 ≤ U 0 * ((1 + Vv 0) ^ (-p.β) * (p.ν * (U 0) ^ p.γ - p.μ * Vv 0)) :=
      mul_nonneg hU0_pos.le (mul_nonneg hcpos.le (by linarith))
    nlinarith [h2]
  -- `u_xx` right-limit `V := G 0 − R 0 + χ₀·CL`.
  set Vlim : ℝ := G 0 - R 0 + p.χ₀ * CL with hVlim_def
  have hUxx_lim : Tendsto (deriv (deriv U)) (nhdsWithin 0 (Set.Ioi 0)) (nhds Vlim) := by
    refine ((hG_lim.sub hR_lim).add (hC_lim.const_mul p.χ₀)).congr' ?_
    rw [← hfilter]
    filter_upwards [self_mem_nhdsWithin] with x hx using (hUxx_eq x hx).symm
  -- Boundary maximum 2nd-derivative test ⇒ `Vlim ≤ 0`.
  have hwcont : ContinuousWithinAt U (Set.Ici 0) 0 := by
    refine (hu_cont_Icc 0 h0Icc).mono_of_mem_nhdsWithin ?_
    have hIcc_eq : Set.Icc (0:ℝ) 1 = Set.Ici (0:ℝ) ∩ Set.Iic 1 := by
      ext z; simp [Set.mem_Icc, Set.mem_Ici, Set.mem_Iic]
    rw [hIcc_eq]
    exact Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h01))
  have hd1U : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt U (deriv U x) x :=
    fun x hx => (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hu_c2 hx).1
  have hd2U : ∀ x ∈ Set.Ioo (0:ℝ) 1,
      HasDerivAt (deriv U) (deriv (deriv U) x) x :=
    fun x hx => (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hu_c2 hx).2
  have hVlim_nonpos : Vlim ≤ 0 :=
    boundary_max_deriv2_rlimit_nonpos h01 hwcont
      (fun x hx => hU_le x hx) hd1U hd2U hNeuU0 hUxx_lim
  -- Assemble: `G 0 = Vlim + R 0 − χ₀·CL ≤ R 0`.
  have hkey : 0 ≤ p.χ₀ * CL := by
    rw [← neg_mul_neg]; exact mul_nonneg (neg_nonneg.2 hχ) (neg_nonneg.2 hCL_nonpos)
  have hG0 : G 0 = Vlim + R 0 - p.χ₀ * CL := by rw [hVlim_def]; ring
  have hfinal : G 0 ≤ R 0 := by rw [hG0]; linarith [hVlim_nonpos, hkey]
  change G 0 ≤ U 0 * (p.a - p.b * (U 0) ^ p.α)
  calc G 0 ≤ R 0 := hfinal
    _ = U 0 * (p.a - p.b * (U 0) ^ p.α) := by simp only [hR_def]
