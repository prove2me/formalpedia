-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomain_generalM_boundary_min_point_left
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:24:13.740133+00:00
-- url     : https://prove2.me/submissions/72eb9f1b-a83e-4978-bca3-c0854ed6ce4d

import Definitions.hex_14.hex_c7.Def_Chemotaxis_Paper2_IntervalDomainMChemDivBoundaryLimit
import Definitions.hex_53.hex_1a.Def_Chemotaxis_Paper3_IntervalDomainPersistenceGeneralMMinPoint
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
lemma Theta_beta_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 ≤ Theta_beta beta := by
  exact (Theta_beta_pos_of_nonneg hbeta).le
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
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
theorem theta_linear_bound_public {p : CM2Params} {V : ℝ}
    (hβ : 1 ≤ p.β) (hV : 0 ≤ V) :
    V / (1 + V) ^ p.β ≤ Theta_beta (p.β - 1) := by
  have hb_nonneg : 0 ≤ p.β - 1 := by linarith
  rcases lt_or_eq_of_le hb_nonneg with hbpos | hbzero
  · by_cases hV0 : V = 0
    · subst hV0
      simp [Theta_beta_nonneg hb_nonneg]
    · have hVpos : 0 < V := lt_of_le_of_ne hV (Ne.symm hV0)
      have h := Lemma_2_5_normalized_Theta_bound
        (beta := p.β - 1) hbpos (v := V) hVpos
      simpa [show 1 + (p.β - 1) = p.β by ring] using h
  · have hpβ : p.β = 1 := by linarith
    rw [hpβ, show (1 : ℝ) - 1 = 0 by ring, Theta_beta_zero]
    have hpos : 0 < 1 + V := by linarith
    rw [Real.rpow_one, div_le_iff₀ hpos]
    linarith
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
namespace Chemotaxis.Paper3
noncomputable section
 def generalMBoundaryChemValue
    (p : CM2Params) (u v : intervalDomainPoint → ℝ) (e : ℝ) : ℝ :=
  intervalDomainLift u e ^ p.m *
    ((1 + intervalDomainLift v e) ^ (-p.β) *
      (p.μ * intervalDomainLift v e -
        p.ν * intervalDomainLift u e ^ p.γ))
 theorem boundaryChemDivM_eq_physicalRep_eventually
    {p : CM2Params} {T t e : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    boundaryChemDivMReal p (u t) (v t) =ᶠ[
      nhdsWithin e (Ioo (0 : ℝ) 1)]
        classicalChemDivMPhysicalRep p u v t := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [boundaryChemDivMReal, dif_pos (Ioo_subset_Icc_self hy)]
  exact intervalDomainMChemotaxisDiv_eq_physicalRep_interior
    hsol ht0 htT hy
/-- Exact left-endpoint physical limit of the faithful divergence. -/
theorem boundaryChemDivM_left_limit_exact
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    Tendsto (boundaryChemDivMReal p (u t) (v t))
      (nhdsWithin (0 : ℝ) (Ioo (0 : ℝ) 1))
      (nhds (generalMBoundaryChemValue p (u t) (v t) 0)) := by
  have ht : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hclosed := hsol.regularity.2.2.2.2.1 t ht
  have hdu : deriv (intervalDomainLift (u t)) 0 = 0 := hclosed.1.2.1
  have hdv : deriv (intervalDomainLift (v t)) 0 = 0 := hclosed.2.2.1
  have hcont := classicalChemDivMPhysicalRep_continuousOn_Icc
    hsol ht0 htT
  have hlim : Tendsto (classicalChemDivMPhysicalRep p u v t)
      (nhdsWithin (0 : ℝ) (Ioo (0 : ℝ) 1))
      (nhds (classicalChemDivMPhysicalRep p u v t 0)) :=
    (hcont 0 ⟨le_rfl, zero_le_one⟩).mono_left
      (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have hvalue : classicalChemDivMPhysicalRep p u v t 0 =
      generalMBoundaryChemValue p (u t) (v t) 0 := by
    simp only [classicalChemDivMPhysicalRep, generalMBoundaryChemValue]
    rw [hdu, hdv]
    ring
  rw [hvalue] at hlim
  exact hlim.congr'
    (boundaryChemDivM_eq_physicalRep_eventually hsol ht0 htT).symm
/-- The exact endpoint physical divergence is bounded above by the
signal-weighted `Theta` coefficient. -/
 theorem generalMBoundaryChemValue_le
    {p : CM2Params} {u v : intervalDomainPoint → ℝ} {e : ℝ}
    (hβ : 1 ≤ p.β) (hu : 0 ≤ intervalDomainLift u e)
    (hv : 0 ≤ intervalDomainLift v e) :
    generalMBoundaryChemValue p u v e ≤
      intervalDomainLift u e ^ p.m *
        (p.μ * Theta_beta (p.β - 1)) := by
  let U : ℝ := intervalDomainLift u e
  let V : ℝ := intervalDomainLift v e
  have htheta := theta_linear_bound_public (p := p) hβ hv
  have hden_nonneg : 0 ≤ (1 + V) ^ (-p.β) :=
    Real.rpow_nonneg (by linarith : 0 ≤ 1 + V) _
  have hUγ_nonneg : 0 ≤ U ^ p.γ := Real.rpow_nonneg hu _
  have hdrop :
      (1 + V) ^ (-p.β) * (p.μ * V - p.ν * U ^ p.γ) ≤
        (1 + V) ^ (-p.β) * (p.μ * V) := by
    apply mul_le_mul_of_nonneg_left _ hden_nonneg
    have : 0 ≤ p.ν * U ^ p.γ := mul_nonneg p.hν.le hUγ_nonneg
    linarith
  have hpow_eq :
      (1 + V) ^ (-p.β) * (p.μ * V) =
        p.μ * (V / (1 + V) ^ p.β) := by
    rw [Real.rpow_neg (le_of_lt (by linarith : 0 < 1 + V))]
    ring
  have hcoeff :
      (1 + V) ^ (-p.β) * (p.μ * V - p.ν * U ^ p.γ) ≤
        p.μ * Theta_beta (p.β - 1) :=
    hdrop.trans (by
      rw [hpow_eq]
      exact mul_le_mul_of_nonneg_left htheta p.hμ.le)
  exact mul_le_mul_of_nonneg_left hcoeff (Real.rpow_nonneg hu _)
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Set Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.MinPersistenceAtoms
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
open Chemotaxis
open Chemotaxis.Paper3

theorem solution
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hχ0 : 0 ≤ p.χ₀) (hβ : 1 ≤ p.β)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hmin : ∀ y ∈ Ioo (0 : ℝ) 1,
      intervalDomainLift (u t) 0 ≤ intervalDomainLift (u t) y) :
    generalMLogisticRhs p (intervalDomainLift (u t) 0) ≤
      deriv (fun r => intervalDomainLift (u r) 0) t := by
  have htmem : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  obtain ⟨_, _, _, hNeu, hClosed, hJDt, _⟩ := hsol.regularity
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let R : ℝ → ℝ := fun x => U x * (p.a - p.b * U x ^ p.α)
  let Gt : ℝ → ℝ := fun x =>
    deriv (fun r => intervalDomainLift (u r) x) t
  let CD : ℝ → ℝ := boundaryChemDivMReal p (u t) (v t)
  let C0 : ℝ := generalMBoundaryChemValue p (u t) (v t) 0
  have h01 : (0 : ℝ) < 1 := by norm_num
  have h0Icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hfilter : nhdsWithin (0 : ℝ) (Ioo 0 1) =
      nhdsWithin 0 (Ioi 0) := nhdsWithin_Ioo_eq_nhdsGT h01
  have hCD_lim : Tendsto CD (nhdsWithin 0 (Ioi 0)) (nhds C0) := by
    rw [← hfilter]
    exact boundaryChemDivM_left_limit_exact hsol ht0 htT
  have hGt_lim : Tendsto Gt (nhdsWithin 0 (Ioi 0)) (nhds (Gt 0)) := by
    have hmaps : MapsTo (fun w => (t, w)) (Icc (0 : ℝ) 1)
        (Ioo (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) := fun w hw => ⟨htmem, hw⟩
    have hcomp : ContinuousOn Gt (Icc (0 : ℝ) 1) :=
      hJDt.1.comp (Continuous.continuousOn
        (by fun_prop : Continuous fun w : ℝ => (t, w))) hmaps
    rw [← hfilter]
    exact (hcomp 0 h0Icc).mono_left
      (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have hUcont : ContinuousOn U (Icc (0 : ℝ) 1) :=
    (hClosed t htmem).1.1.continuousOn
  have hR_lim : Tendsto R (nhdsWithin 0 (Ioi 0)) (nhds (R 0)) := by
    have hRcont : ContinuousOn R (Icc (0 : ℝ) 1) :=
      hUcont.mul (continuousOn_const.sub
        (continuousOn_const.mul
          (hUcont.rpow_const (fun _ _ => Or.inr p.hα.le))))
    rw [← hfilter]
    exact (hRcont 0 h0Icc).mono_left
      (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have hpde_eq : ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (deriv U) x = Gt x + p.χ₀ * CD x - R x := by
    intro x hx
    have hpu := Chemotaxis.Paper2.IsPaper2ClassicalSolution.pde_u
      (D := intervalDomainM) hsol ht0 htT
        (x := (⟨x, Ioo_subset_Icc_self hx⟩ : intervalDomainPoint)) hx
    have etd : intervalDomainM.timeDeriv u t
        (⟨x, Ioo_subset_Icc_self hx⟩ : intervalDomainPoint) = Gt x := by
      change deriv (fun r =>
        u r (⟨x, Ioo_subset_Icc_self hx⟩ : intervalDomainPoint)) t = Gt x
      simp only [Gt]
      congr 1
      funext r
      rw [intervalDomainLift, dif_pos (Ioo_subset_Icc_self hx)]
    have elap : intervalDomainM.laplacian (u t)
        (⟨x, Ioo_subset_Icc_self hx⟩ : intervalDomainPoint) =
        deriv (deriv U) x := rfl
    have ecd : intervalDomainM.chemotaxisDiv p (u t) (v t)
        (⟨x, Ioo_subset_Icc_self hx⟩ : intervalDomainPoint) = CD x := by
      change intervalDomainChemotaxisDivM p (u t) (v t)
        (⟨x, Ioo_subset_Icc_self hx⟩ : intervalDomainPoint) = CD x
      simp [CD, boundaryChemDivMReal, Ioo_subset_Icc_self hx]
    have eu : u t (⟨x, Ioo_subset_Icc_self hx⟩ : intervalDomainPoint) = U x := by
      change u t (⟨x, Ioo_subset_Icc_self hx⟩ : intervalDomainPoint) =
        intervalDomainLift (u t) x
      rw [intervalDomainLift, dif_pos (Ioo_subset_Icc_self hx)]
    rw [etd, elap, ecd, eu] at hpu
    simp only [R]
    linarith
  let Vlim : ℝ := Gt 0 + p.χ₀ * C0 - R 0
  have hUxx_lim : Tendsto (deriv (deriv U))
      (nhdsWithin 0 (Ioi 0)) (nhds Vlim) := by
    refine ((hGt_lim.add (hCD_lim.const_mul p.χ₀)).sub hR_lim).congr' ?_
    rw [← hfilter]
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hpde_eq x hx).symm
  have hU2 : ContDiffOn ℝ 2 U (Icc (0 : ℝ) 1) :=
    (hClosed t htmem).1.1
  have hU2Ioo := hU2.mono Ioo_subset_Icc_self
  have hNeu0 : Tendsto (deriv U) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    (hNeu t htmem).1.1
  have hwcont : ContinuousWithinAt U (Ici 0) 0 := by
    refine (hUcont 0 h0Icc).mono_of_mem_nhdsWithin ?_
    have hIcc_eq : Icc (0 : ℝ) 1 = Ici (0 : ℝ) ∩ Iic 1 := by
      ext z
      simp [mem_Icc, mem_Ici, mem_Iic]
    rw [hIcc_eq]
    exact Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h01))
  have hd1 : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt U (deriv U x) x := fun x hx =>
    (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hU2Ioo hx).1
  have hd2 : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (deriv U) (deriv (deriv U) x) x := fun x hx =>
    (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hU2Ioo hx).2
  have hVlim : 0 ≤ Vlim :=
    boundary_min_deriv2_rlimit_nonneg h01 hwcont hmin hd1 hd2
      hNeu0 hUxx_lim
  have hU0pos : 0 < U 0 := by
    simpa [U, intervalDomainLift] using
      hsol.u_pos_prime (x := (⟨0, h0Icc⟩ : intervalDomainPoint)) ht0 htT
  have hV0nn : 0 ≤ intervalDomainLift (v t) 0 := by
    simpa [intervalDomainLift] using
      hsol.v_nonneg (x := (⟨0, h0Icc⟩ : intervalDomainPoint)) ht0 htT
  have hC0_le : C0 ≤ U 0 ^ p.m *
      (p.μ * Theta_beta (p.β - 1)) := by
    exact generalMBoundaryChemValue_le hβ hU0pos.le hV0nn
  have hchem :
      -p.χ₀ * (U 0 ^ p.m * (p.μ * Theta_beta (p.β - 1))) ≤
        -p.χ₀ * C0 :=
    mul_le_mul_of_nonpos_left hC0_le (by linarith : -p.χ₀ ≤ 0)
  have hpow : U 0 * (p.b * U 0 ^ p.α) =
      p.b * U 0 ^ (1 + p.α) := by
    rw [Real.rpow_add_of_nonneg hU0pos.le
      (by norm_num : 0 ≤ (1 : ℝ)) p.hα.le, Real.rpow_one]
    ring
  have hGt : R 0 - p.χ₀ * C0 ≤ Gt 0 := by
    dsimp [Vlim] at hVlim
    linarith
  change generalMLogisticRhs p (U 0) ≤ Gt 0
  simp only [generalMLogisticRhs, generalMChemLoss, R] at hGt ⊢
  nlinarith [hGt, hchem, hpow]
