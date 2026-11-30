-- Prove2me | solution 2 for XerothNullConeClosedCut.abel_closed_cut_opposite_iterated_limits
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:56:01.012202+00:00
-- url     : https://prove2.me/submissions/daf0d3c7-17cc-4dd4-89fe-91d35625a3bd

import Mathlib
import Theorems.hex_55.hex_81.Thm_NullCone_WeightedSwap_wang_unequal_weight_cutoff_limits

open Finset Filter Topology NullCone.WeightedSwap
open scoped lp

private theorem reference_one : referenceResponse 1 1 0 = 1 := by
  norm_num [referenceResponse, swapChange, swapForm]

private noncomputable def dampedAmplitude (t : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ range (8 * N), t ^ j *
    signedBlock 0 (referenceResponse 1 1 0) 1 (if j ∈ range N then 1 else 0)

private theorem dampedAmplitude_eq (t : ℝ) (N : ℕ) :
    dampedAmplitude t N =
      (3 * (∑ j ∈ range N, t ^ j) - ∑ j ∈ range (8 * N), t ^ j) / 2 := by
  have hsub : range N ⊆ range (8 * N) := range_mono (by omega)
  unfold dampedAmplitude
  calc
    _ = ∑ j ∈ range (8 * N), (3 * (if j ∈ range N then t ^ j else 0) - t ^ j) / 2 := by
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ range N
      · norm_num [hj, reference_one, signedBlock, swapChange, swapForm]
        ring
      · norm_num [hj, reference_one, signedBlock, swapChange, swapForm]
        ring
    _ = _ := by
      rw [← sum_div, sum_sub_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter,
        inter_eq_right.mpr hsub]

private theorem undampedAmplitude (N : ℕ) :
    dampedAmplitude 1 N = signedAmplitude 1 1 0 (range (8 * N)) (range N) := by
  have hsub : range N ⊆ range (8 * N) := range_mono (by omega)
  simp only [dampedAmplitude, signedAmplitude, union_eq_left.mpr hsub, Real.sqrt_one,
    Complex.ofReal_one, one_pow, one_mul]
  exact sum_congr rfl fun j hj => by simp [hj]

theorem solution :
    let q : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 2)
    let S : ℕ → ℕ → ℝ := fun m N => ∑ j ∈ range N, (q m)^j
    let Z : ℕ → ℕ → ℝ := fun m N => (3 * S m N - S m (8*N))/2
    (∀ m, Tendsto (Z m) atTop (𝓝 ((m:ℝ)+2))) ∧
    (∀ N, Tendsto (fun m => Z m N) atTop (𝓝 (-(5/2:ℝ)*N))) ∧
    Tendsto (fun m : ℕ => (m:ℝ)+2) atTop atTop ∧
    Tendsto (fun N : ℕ => -(5/2:ℝ)*N) atTop atBot := by
  dsimp only
  let q : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 2)
  let S : ℕ → ℕ → ℝ := fun m N => ∑ j ∈ range N, (q m) ^ j
  let Z : ℕ → ℕ → ℝ := fun m N => (3 * S m N - S m (8 * N)) / 2
  change (∀ m, Tendsto (Z m) atTop (𝓝 ((m : ℝ) + 2))) ∧
    (∀ N, Tendsto (fun m => Z m N) atTop (𝓝 (-(5/2 : ℝ) * N))) ∧
    Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop ∧
    Tendsto (fun N : ℕ => -(5/2 : ℝ) * N) atTop atBot
  let b : HilbertBasis (ℕ ⊕ ℕ) ℂ ℓ²(ℕ ⊕ ℕ, ℂ) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  obtain ⟨_, _, _, hfinite, _, hneg⟩ :=
    wang_unequal_weight_cutoff_limits b 1 1 0 8 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have heval (N : ℕ) : signedAmplitude 1 1 0 (range (8 * N)) (range N) =
      -(5/2 : ℝ) * N := by
    rw [hfinite 8 (by norm_num) N, reference_one]
    norm_num
  have hscale : Tendsto (fun N : ℕ => 8 * N) atTop atTop :=
    tendsto_atTop_mono (fun N => by change N ≤ 8 * N; omega) tendsto_id
  have hmass : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hq : Tendsto q atTop (𝓝 1) := by
    have hinv := tendsto_inv_atTop_zero.comp hmass
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [q, one_div, Function.comp_def, sub_zero] using h1.sub hinv
  refine ⟨?_, ?_, hmass, ?_⟩
  · intro m
    have hm : 0 < (m : ℝ) + 2 := by positivity
    have hzero : 0 ≤ q m := by
      dsimp [q]
      exact sub_nonneg.2 ((div_le_iff₀ hm).2 (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    have hnorm : ‖q m‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hzero]
      dsimp [q]
      exact sub_lt_self _ (by positivity)
    have hvalue : (1 - q m)⁻¹ = (m : ℝ) + 2 := by
      simp [q, one_div]
    have hgeom : Tendsto (S m) atTop (𝓝 ((m : ℝ) + 2)) := by
      rw [← hvalue]
      exact (hasSum_geometric_of_norm_lt_one hnorm).tendsto_sum_nat
    have hthree : Tendsto (fun _ : ℕ => (3 : ℝ)) atTop (𝓝 3) := tendsto_const_nhds
    have hZ := ((hthree.mul hgeom).sub (hgeom.comp hscale)).div_const (2 : ℝ)
    rw [show ((3 : ℝ) * ((m : ℝ) + 2) - ((m : ℝ) + 2)) / 2 = (m : ℝ) + 2 by ring] at hZ
    exact hZ
  · intro N
    have hcont : Continuous (fun t => dampedAmplitude t N) := by
      unfold dampedAmplitude
      exact continuous_finsetSum _ (fun _ _ => (continuous_id.pow _).mul continuous_const)
    have hZ := hcont.continuousAt.tendsto.comp hq
    rw [undampedAmplitude, heval] at hZ
    simpa only [Function.comp_def, dampedAmplitude_eq] using hZ
  · simpa only [heval] using hneg
