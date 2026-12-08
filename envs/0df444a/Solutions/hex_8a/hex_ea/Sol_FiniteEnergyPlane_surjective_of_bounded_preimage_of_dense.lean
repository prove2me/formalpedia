-- Prove2me | solution 1 for FiniteEnergyPlane.surjective_of_bounded_preimage_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:09:54.885017+00:00
-- url     : https://prove2.me/submissions/4ba62d02-436d-4626-966d-459958ca20d0

import Mathlib.Analysis.Normed.Module.FiniteDimension

open Metric Filter Topology

/-- A continuous linear map from a closed subspace of a Banach space onto a subspace `Y` is
surjective when every vector of a subspace `D` with `D ≤ Y ⊆ closure D` has a preimage of norm at
most `C` times its norm. -/
theorem solution {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Submodule ℝ E) (hX : IsClosed (X : Set E)) (Y : Submodule ℝ F) (T : X →L[ℝ] Y)
    (D : Submodule ℝ F) (hDY : D ≤ Y) (hYD : (Y : Set F) ⊆ closure (D : Set F)) (C : ℝ)
    (hC : ∀ y ∈ D, ∃ x : E, ∃ hx : x ∈ X, (T ⟨x, hx⟩ : F) = y ∧ ‖x‖ ≤ C * ‖y‖) :
    Function.Surjective T := by
  haveI : CompleteSpace X := hX.completeSpace_coe
  set K := max C 0 * (3 / 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hC' : ∀ y : Y, ∃ x : X, dist (T x) y ≤ 1 / 2 * ‖y‖ ∧ ‖x‖ ≤ K * ‖y‖ := by
    intro y
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy], by simp [hy]⟩
    have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hyn : ‖y‖ = ‖(y : F)‖ := rfl
    have hmem : (y : F) ∈ closure (D : Set F) := hYD y.2
    obtain ⟨d, hdD, hd⟩ := Metric.mem_closure_iff.mp hmem (‖y‖ / 2) (by positivity)
    obtain ⟨x, hx, hTx, hxn⟩ := hC d hdD
    rw [dist_eq_norm] at hd
    have hdn : ‖d‖ ≤ 3 / 2 * ‖y‖ := by
      have := norm_sub_norm_le d (y : F)
      have := norm_sub_rev (y : F) d
      linarith
    refine ⟨⟨x, hx⟩, ?_, ?_⟩
    · show dist ((T ⟨x, hx⟩ : Y) : F) (y : F) ≤ 1 / 2 * ‖y‖
      rw [hTx, dist_comm, dist_eq_norm]; linarith
    · show ‖x‖ ≤ K * ‖y‖
      calc ‖x‖ ≤ C * ‖d‖ := hxn
        _ ≤ max C 0 * ‖d‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ ≤ max C 0 * (3 / 2 * ‖y‖) := mul_le_mul_of_nonneg_left hdn (le_max_right _ _)
        _ = K * ‖y‖ := by rw [hK]; ring
  intro y
  choose g hg using hC'
  let h y := y - T (g y)
  have hle : ∀ y, ‖h y‖ ≤ 1 / 2 * ‖y‖ := by
    intro y
    rw [← dist_eq_norm, dist_comm]
    exact (hg y).1
  have hnle : ∀ n : ℕ, ‖h^[n] y‖ ≤ (1 / 2) ^ n * ‖y‖ := by
    intro n
    induction n with
    | zero => simp only [one_div, one_mul, Function.iterate_zero_apply, pow_zero, le_rfl]
    | succ n IH =>
      rw [Function.iterate_succ']
      apply le_trans (hle _) _
      rw [pow_succ', mul_assoc]
      gcongr
  let u n := g (h^[n] y)
  have ule : ∀ n, ‖u n‖ ≤ (1 / 2) ^ n * (K * ‖y‖) := fun n ↦ by
    apply le_trans (hg _).2
    calc
      K * ‖h^[n] y‖ ≤ K * ((1 / 2) ^ n * ‖y‖) := by gcongr; exact hnle n
      _ = (1 / 2) ^ n * (K * ‖y‖) := by ring
  have sNu : Summable fun n => ‖u n‖ := by
    refine .of_nonneg_of_le (fun n => norm_nonneg _) ule ?_
    exact Summable.mul_right _ (summable_geometric_of_lt_one (by simp) (by norm_num))
  have su : Summable u := sNu.of_norm
  let x := tsum u
  have fsumeq : ∀ n : ℕ, T (∑ i ∈ Finset.range n, u i) = y - h^[n] y := by
    intro n
    induction n with
    | zero => simp [T.map_zero]
    | succ n IH => rw [Finset.sum_range_succ, T.map_add, IH, Function.iterate_succ_apply', sub_add]
  have : Tendsto (fun n => ∑ i ∈ Finset.range n, u i) atTop (𝓝 x) := su.hasSum.tendsto_sum_nat
  have L₁ : Tendsto (fun n => T (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (T x)) :=
    (T.continuous.tendsto _).comp this
  simp only [fsumeq] at L₁
  have L₂ : Tendsto (fun n => y - h^[n] y) atTop (𝓝 (y - 0)) := by
    refine tendsto_const_nhds.sub ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hnle ?_
    rw [← zero_mul ‖y‖]
    refine (_root_.tendsto_pow_atTop_nhds_zero_of_lt_one ?_ ?_).mul tendsto_const_nhds <;> norm_num
  have feq : T x = y - 0 := tendsto_nhds_unique L₁ L₂
  rw [sub_zero] at feq
  exact ⟨x, feq⟩


