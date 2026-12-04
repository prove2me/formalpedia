-- Prove2me | solution 1 for FiniteEnergyPlane.exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_of_exhaustion
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T18:34:40.327472+00:00
-- url     : https://prove2.me/submissions/384219db-0088-436d-a59d-1340740e6075

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.UniformConvergence
import Theorems.hex_c6.hex_5f.Thm_FiniteEnergyPlane_exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

theorem bpco_exh
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {s : Set X} (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (f : ℕ → X → Y)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hf : ∀ ν, ContDiffOn ℝ ∞ (f ν) {x | x ∈ s ∧ ‖x‖ < R ν})
    (hb : ∀ K ⊆ s, IsCompact K → ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ m (f ν) s x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → Y, ContDiffOn ℝ ∞ v s ∧
      ∀ K ⊆ s, IsCompact K → ∀ m : ℕ,
        TendstoUniformlyOn (fun ν => iteratedFDerivWithin ℝ m (f (φ ν)) s)
          (iteratedFDerivWithin ℝ m v s) atTop K := by
  have hsu : UniqueDiffOn ℝ s := uniqueDiffOn_convex hs hs'
  -- the cutoffs
  let bump : ∀ ν, 1 ≤ R ν → ContDiffBump (0 : X) := fun ν h =>
    ⟨R ν / 4, R ν / 2, by linarith, by linarith⟩
  let χ : ℕ → X → ℝ := fun ν => if h : 1 ≤ R ν then ⇑(bump ν h) else 0
  let g : ℕ → X → Y := fun ν x => χ ν x • f ν x
  -- g agrees with f near every point of norm < R ν / 4
  have hgf : ∀ ν, 1 ≤ R ν → ∀ x, ‖x‖ < R ν / 4 → g ν x = f ν x := by
    intro ν h x hx
    have : χ ν x = 1 := by
      simp only [χ, dif_pos h]
      exact (bump ν h).one_of_mem_closedBall (by simpa using hx.le)
    simp [g, this]
  -- g is smooth on s
  have hgs : ∀ ν, ContDiffOn ℝ ∞ (g ν) s := by
    intro ν
    by_cases h : 1 ≤ R ν
    · apply contDiffOn_of_locally_contDiffOn
      intro x hx
      by_cases hxR : ‖x‖ < R ν
      · refine ⟨ball 0 (R ν), isOpen_ball, by simpa using hxR, ?_⟩
        have hset : s ∩ ball 0 (R ν) = {x | x ∈ s ∧ ‖x‖ < R ν} := by
          ext y; simp
        rw [hset]
        have hχ : ContDiff ℝ ∞ (χ ν) := by
          simp only [χ, dif_pos h]
          exact (bump ν h).contDiff
        exact hχ.contDiffOn.smul (hf ν)
      · refine ⟨(closedBall 0 (R ν / 2))ᶜ, isClosed_closedBall.isOpen_compl, ?_, ?_⟩
        · simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
          linarith [not_lt.1 hxR]
        · refine (contDiffOn_const (c := (0 : Y))).congr fun y hy => ?_
          have hy' : R ν / 2 ≤ dist y 0 := by
            have := hy.2
            simp only [mem_compl_iff, mem_closedBall, not_le] at this
            exact this.le
          have : χ ν y = 0 := by
            simp only [χ, dif_pos h]
            exact (bump ν h).zero_of_le_dist hy'
          simp [g, this]
    · refine (contDiffOn_const (c := (0 : Y))).congr fun y _ => ?_
      simp [g, χ, dif_neg h]
  -- bounds for g, for every index
  have hgb : ∀ K ⊆ s, IsCompact K → ∀ m : ℕ, ∃ M : ℝ, ∀ ν, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ m (g ν) s x‖ ≤ M := by
    intro K hKs hK m
    obtain ⟨M₀, hM₀⟩ := hb K hKs hK m
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    have hev : ∀ᶠ ν in atTop, 1 ≤ R ν ∧ r < R ν / 4 :=
      (hR.eventually_ge_atTop 1).and (hR.eventually_gt_atTop (4 * r))
        |>.mono fun ν h => ⟨h.1, by linarith [h.2]⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hM₀.and hev)
    -- equality of the within-derivatives for large ν
    have heq : ∀ ν ≥ N, ∀ x ∈ K,
        iteratedFDerivWithin ℝ m (g ν) s x = iteratedFDerivWithin ℝ m (f ν) s x := by
      intro ν hν x hx
      obtain ⟨-, h1, h2⟩ := hN ν hν
      have hxb : ‖x‖ < R ν / 4 := lt_of_le_of_lt (by simpa using hr hx) h2
      have hloc : g ν =ᶠ[𝓝[s] x] f ν := by
        apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
        filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball (0 : X) (R ν / 4) by simpa using hxb)]
          with y hy
        exact hgf ν h1 y (by simpa using hy)
      exact hloc.iteratedFDerivWithin_eq (hgf ν h1 x hxb) m
    -- early indices are bounded by continuity
    have hearly : ∀ ν, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ‖iteratedFDerivWithin ℝ m (g ν) s x‖ ≤ B := by
      intro ν
      have hc : ContinuousOn (iteratedFDerivWithin ℝ m (g ν) s) K :=
        ((hgs ν).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hsu).mono hKs
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
      exact ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩
    choose B hB0 hB using hearly
    refine ⟨max M₀ (∑ ν ∈ Finset.range N, B ν), fun ν x hx => ?_⟩
    by_cases hνN : N ≤ ν
    · rw [heq ν hνN x hx]
      exact ((hN ν hνN).1 x hx).trans (le_max_left _ _)
    · refine (hB ν x hx).trans (le_trans ?_ (le_max_right _ _))
      exact Finset.single_le_sum (fun i _ => hB0 i) (Finset.mem_range.2 (not_le.1 hνN))
  obtain ⟨φ, hφ, v, hvs, hconv⟩ :=
    exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin hs hs' g hgs hgb
  refine ⟨φ, hφ, v, hvs, fun K hKs hK m => (hconv K hKs hK m).congr ?_⟩
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  have hRφ : Tendsto (fun j => R (φ j)) atTop atTop := hR.comp hφ.tendsto_atTop
  filter_upwards [hRφ.eventually_ge_atTop 1, hRφ.eventually_gt_atTop (4 * r)] with j h1 h2
  intro x hx
  have hxb : ‖x‖ < R (φ j) / 4 := lt_of_le_of_lt (by simpa using hr hx) (by linarith)
  have hloc : g (φ j) =ᶠ[𝓝[s] x] f (φ j) := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball (0 : X) (R (φ j) / 4) by simpa using hxb)]
      with y hy
    exact hgf (φ j) h1 y (by simpa using hy)
  exact hloc.iteratedFDerivWithin_eq (hgf (φ j) h1 x hxb) m

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

theorem solution
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {s : Set X} (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (f : ℕ → X → Y)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hf : ∀ ν, ContDiffOn ℝ ∞ (f ν) {x | x ∈ s ∧ ‖x‖ < R ν})
    (hb : ∀ K ⊆ s, IsCompact K → ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ m (f ν) s x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → Y, ContDiffOn ℝ ∞ v s ∧
      ∀ K ⊆ s, IsCompact K → ∀ m : ℕ,
        TendstoUniformlyOn (fun ν => iteratedFDerivWithin ℝ m (f (φ ν)) s)
          (iteratedFDerivWithin ℝ m v s) atTop K :=
  FiniteEnergyPlane.bpco_exh hs hs' f R hR hf hb
