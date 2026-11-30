-- Prove2me | solution 1 for Section4.FiniteHalfspace.exists_bounded_finiteIntersection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:47:44.009902+00:00
-- url     : https://prove2.me/submissions/9fb30de4-e992-405d-938f-e5f9e32f616c

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Theorems.hex_73.hex_83.Thm_Section4_FiniteHalfspace_mem_halfspace
import Theorems.hex_93.hex_7b.Thm_Section4_FiniteHalfspace_mem_finiteIntersection
import Theorems.hex_b1.hex_bc.Thm_Section4_FiniteHalfspace_mem_fullIntersection
attribute [local simp] Section4.FiniteHalfspace.mem_halfspace
attribute [local simp] Section4.FiniteHalfspace.mem_finiteIntersection
attribute [local simp] Section4.FiniteHalfspace.mem_fullIntersection

set_option autoImplicit false
open Filter Metric Set
open scoped Topology
open Section4 Section4.FiniteHalfspace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Section4.FiniteHalfspace
theorem _root_.solution [FiniteDimensional ℝ V]
    (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ)
    (hdetect : ∀ v : V, v ≠ 0 → ∃ n, b n v < 0) :
    ∃ I : Finset ℕ, Bornology.IsBounded (finiteIntersection e b I) := by
  let U : ℕ → Set V := fun n ↦ {v | b n v < 0}
  have hUopen : ∀ n, IsOpen (U n) := fun n ↦
    isOpen_lt (b n).continuous continuous_const
  have hcover : sphere (0 : V) 1 ⊆ ⋃ n, U n := by
    intro v hv
    have hv0 : v ≠ 0 := by
      intro h
      subst v
      norm_num [mem_sphere] at hv
    obtain ⟨n, hn⟩ := hdetect v hv0
    exact mem_iUnion.2 ⟨n, hn⟩
  obtain ⟨I, hI⟩ :=
    (isCompact_sphere (0 : V) 1).elim_finite_subcover U hUopen hcover
  let J : Finset ℕ := insert 0 I
  have hJ : J.Nonempty := ⟨0, Finset.mem_insert_self 0 I⟩
  let m : V → ℝ := fun v ↦ J.inf' hJ fun n ↦ b n v
  have hm_cont : Continuous m := by
    exact Continuous.finset_inf'_apply hJ fun n _ ↦ (b n).continuous
  have hm_neg : ∀ v ∈ sphere (0 : V) 1, m v < 0 := by
    intro v hv
    rcases mem_iUnion.1 (hI hv) with ⟨n, hn⟩
    rcases mem_iUnion.1 hn with ⟨hnI, hnv⟩
    exact lt_of_le_of_lt (Finset.inf'_le (fun i ↦ b i v) (Finset.mem_insert_of_mem hnI)) hnv
  obtain ⟨δ, hδ, hmargin⟩ :=
    (isCompact_sphere (0 : V) 1).exists_forall_le'
      hm_cont.neg.continuousOn (fun v hv ↦ neg_pos.2 (hm_neg v hv))
  let C : ℝ := ∑ n ∈ J, |e n|
  have hC : 0 ≤ C := by
    exact Finset.sum_nonneg fun n _ ↦ abs_nonneg (e n)
  refine ⟨J, (Metric.isBounded_iff_subset_closedBall (0 : V)).2 ⟨C / δ, ?_⟩⟩
  intro v hv
  rw [mem_closedBall, dist_zero_right]
  by_cases hv0 : v = 0
  · subst v
    simpa using div_nonneg hC hδ.le
  · have hvnorm : 0 < ‖v‖ := norm_pos_iff.2 hv0
    let u : V := ‖v‖⁻¹ • v
    have hunorm : ‖u‖ = 1 := by
      simp [u, norm_smul, hvnorm.ne']
    have hu_sphere : u ∈ sphere (0 : V) 1 := by
      simpa [mem_sphere, dist_zero_right] using hunorm
    have hδu : δ ≤ -m u := hmargin u hu_sphere
    obtain ⟨i, hiJ, hmi⟩ := J.exists_mem_eq_inf' hJ fun n ↦ b n u
    have hbiu : b i u ≤ -δ := by
      rw [← hmi]
      linarith
    have hv_eq : ‖v‖ • u = v := by
      simp [u, smul_smul, hvnorm.ne']
    have hscale : b i v = ‖v‖ * b i u := by
      calc
        b i v = b i (‖v‖ • u) := congrArg (b i) hv_eq.symm
        _ = ‖v‖ • b i u := map_smul (b i) ‖v‖ u
        _ = ‖v‖ * b i u := by rw [smul_eq_mul]
    have hbiv : b i v ≤ -(‖v‖ * δ) := by
      rw [hscale]
      nlinarith [mul_le_mul_of_nonneg_left hbiu hvnorm.le]
    have haffine : 0 ≤ e i + b i v := hv i hiJ
    have heiC : |e i| ≤ C := by
      exact Finset.single_le_sum (fun n _ ↦ abs_nonneg (e n)) hiJ
    apply (le_div_iff₀ hδ).2
    nlinarith [le_abs_self (e i)]
end Section4.FiniteHalfspace
