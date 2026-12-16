-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_infValue_v_isCoboundedUnder
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:19:15.176049+00:00
-- url     : https://prove2.me/submissions/0169b4d0-e4ec-4d7f-83d1-d8b84ca55d52

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib
import Theorems.hex_f1.hex_82.Thm_Chemotaxis_MinPersistenceAtoms_elliptic_sup_bound

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
lemma IsPaper2GlobalClassicalSolution.classical
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {p : CM2Params} {T : ℝ}
    {u v : ℝ → D.Point → ℝ}
    (h : IsPaper2GlobalClassicalSolution D p u v) (hT : 0 < T) :
    IsPaper2ClassicalSolution D p T u v :=
  h T hT
end
end Chemotaxis.Paper2
end

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
lemma PositiveGlobalBoundedSolution.classical
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2GlobalClassicalSolution D p u v :=
  h.1
lemma PositiveGlobalBoundedSolution.bounded
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2Bounded D u :=
  h.2.1
end
end Chemotaxis.Paper3
end

section
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms
namespace Chemotaxis.Paper3
noncomputable section
theorem intervalDomainM_abs_lift_le_supNorm
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |intervalDomainLift (u t) y| ≤ intervalDomainSupNorm (u t) := by
  classical
  have hcont : ContinuousOn (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
  have hbdd : BddAbove
      (Set.range (fun x : intervalDomainPoint => |u t x|)) := by
    obtain ⟨B, hB⟩ :=
      (isCompact_Icc.image_of_continuousOn hcont.abs).bddAbove
    refine ⟨B, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hBx := hB ⟨x.1, x.2, rfl⟩
    have hlift : intervalDomainLift (u t) x.1 = u t x :=
      intervalDomainLift_coe_apply (u t) x
    simpa only [hlift] using hBx
  have hle : |u t ⟨y, hy⟩| ≤ intervalDomainSupNorm (u t) :=
    le_csSup hbdd ⟨⟨y, hy⟩, rfl⟩
  simpa [intervalDomainLift, hy] using hle
end
end Chemotaxis.Paper3
end

open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.MinPersistenceAtoms
open Chemotaxis
open Chemotaxis.Paper3

theorem solution
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    IsCoboundedUnder GE.ge atTop
      (fun t => intervalDomainM.infValue (v t)) := by
  rcases hsol.bounded with ⟨M, hM⟩
  set M0 : ℝ := max M 0
  set B : ℝ := p.ν * M0 ^ p.γ
  have hceil : ∀ᶠ t in atTop, intervalDomainM.infValue (v t) ≤ B / p.μ := by
    filter_upwards [hM, eventually_ge_atTop (1 : ℝ)] with t hMt ht1
    have htpos : 0 < t := lt_of_lt_of_le one_pos ht1
    have hclass := hsol.classical.classical (T := t + 1) (by linarith)
    have htmem : t ∈ Set.Ioo (0 : ℝ) (t + 1) := ⟨htpos, by linarith⟩
    obtain ⟨hOpen, _, _, hNeu, hClosed, _, _⟩ := hclass.regularity
    have hv_c2 : ContDiffOn ℝ 2 (intervalDomainLift (v t))
        (Set.Ioo (0 : ℝ) 1) := (hOpen t htmem).2
    have hv_cont : ContinuousOn (intervalDomainLift (v t))
        (Set.Icc (0 : ℝ) 1) := (hClosed t htmem).2.1.continuousOn
    have hNeu0 : Tendsto (deriv (intervalDomainLift (v t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := (hNeu t htmem).2.1
    have hNeu1 : Tendsto (deriv (intervalDomainLift (v t)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := (hNeu t htmem).2.2
    have hd1 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (intervalDomainLift (v t)) y := by
      intro y hy
      exact (hv_c2.differentiableOn (by norm_num)).differentiableAt
        (isOpen_Ioo.mem_nhds hy)
    have hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (deriv (intervalDomainLift (v t))) y := by
      intro y hy
      exact ((contDiffOn_two_hasDerivAt_pair isOpen_Ioo hv_c2 hy).2).differentiableAt
    have hPDE : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        deriv (deriv (intervalDomainLift (v t))) y =
          p.μ * intervalDomainLift (v t) y -
            p.ν * (intervalDomainLift (u t) y) ^ p.γ := by
      intro y hy
      let xy : intervalDomain.Point := ⟨y, Set.Ioo_subset_Icc_self hy⟩
      have hpv := Chemotaxis.Paper2.IsPaper2ClassicalSolution.pde_v
        (D := intervalDomainM) hclass htpos (by linarith : t < t + 1)
          (x := xy) hy
      have hlap : intervalDomainM.laplacian (v t) xy =
          deriv (deriv (intervalDomainLift (v t))) y := rfl
      have hv_eq : intervalDomainLift (v t) y = v t xy :=
        intervalDomainLift_apply_of_mem _ (Set.Ioo_subset_Icc_self hy)
      have hu_eq : intervalDomainLift (u t) y = u t xy :=
        intervalDomainLift_apply_of_mem _ (Set.Ioo_subset_Icc_self hy)
      rw [hlap, ← hv_eq, ← hu_eq] at hpv
      linarith [hpv]
    have hSrc : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        |p.ν * (intervalDomainLift (u t) y) ^ p.γ| ≤ B := by
      intro y hy
      let xy : intervalDomain.Point := ⟨y, Set.Ioo_subset_Icc_self hy⟩
      have hu_eq : intervalDomainLift (u t) y = u t xy :=
        intervalDomainLift_apply_of_mem _ (Set.Ioo_subset_Icc_self hy)
      have hu_nn : 0 ≤ intervalDomainLift (u t) y := by
        rw [hu_eq]
        exact (Chemotaxis.Paper2.IsPaper2ClassicalSolution.u_pos_prime
          (D := intervalDomainM) hclass htpos
            (by linarith : t < t + 1) (x := xy)).le
      have habsM : |intervalDomainLift (u t) y| ≤ M :=
        (intervalDomainM_abs_lift_le_supNorm hclass htmem
          (Set.Ioo_subset_Icc_self hy)).trans hMt
      have hu_le : intervalDomainLift (u t) y ≤ M0 :=
        (le_trans (le_abs_self _) habsM).trans (le_max_left _ _)
      have hpow : (intervalDomainLift (u t) y) ^ p.γ ≤ M0 ^ p.γ :=
        Real.rpow_le_rpow hu_nn hu_le p.hγ.le
      have hnn : 0 ≤ p.ν * (intervalDomainLift (u t) y) ^ p.γ :=
        mul_nonneg p.hν.le (Real.rpow_nonneg hu_nn _)
      simpa [B, abs_of_nonneg hnn] using
        mul_le_mul_of_nonneg_left hpow p.hν.le
    have hv_bound := elliptic_sup_bound (w := intervalDomainLift (v t))
      (Src := fun y => p.ν * (intervalDomainLift (u t) y) ^ p.γ)
      (μ := p.μ) (B := B) p.hμ hv_cont hd1 hd2 hPDE hSrc hNeu0 hNeu1
    let x0 : intervalDomain.Point := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    have hv0 : v t x0 ≤ B / p.μ := by
      have hv0_lift : intervalDomainLift (v t) 0 = v t x0 :=
        intervalDomainLift_apply_of_mem (v t) ⟨le_rfl, zero_le_one⟩
      simpa [hv0_lift] using hv_bound 0 ⟨le_rfl, zero_le_one⟩
    change sInf (Set.range (v t)) ≤ B / p.μ
    have hbdd : BddBelow (Set.range (v t)) := by
      refine ⟨0, ?_⟩
      rintro y ⟨x, rfl⟩
      exact Chemotaxis.Paper2.IsPaper2ClassicalSolution.v_nonneg
        (D := intervalDomainM) hclass htpos
          (by linarith : t < t + 1) (x := x)
    exact (csInf_le hbdd ⟨x0, rfl⟩).trans hv0
  exact isCoboundedUnder_ge_of_eventually_le atTop hceil
