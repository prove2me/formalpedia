-- Prove2me | solution 3 for XerothNullConeClosedCut.abel_closed_cut_opposite_iterated_limits
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T06:19:20.875131+00:00
-- url     : https://prove2.me/submissions/fc3f2245-b174-48c2-b2f8-17fd78fecb2c

import Mathlib
import Theorems.hex_9a.hex_17.Thm_NullCone_EqualRank_equal_rank_cutoffs

open Finset Filter Topology NullCone.EqualRank

private noncomputable def cutAmplitude (r : Route) : ℕ → ℝ
  | 0 => 0
  | k + 1 => twiceAmplitude (1 / 8) 0 (firstBand k) (secondBand r k)

private theorem alignedAmplitude (n : ℕ) : cutAmplitude .aligned n = (3 / 2 : ℝ) * n := by
  cases n with
  | zero => simp [cutAmplitude]
  | succ k =>
      rw [cutAmplitude, equal_rank_cutoffs.{0}.2.2.2 _ _ _ _]
      simp [value, Nat.cast_succ]
      ring

private theorem opposedAmplitude (n : ℕ) : cutAmplitude .opposed n = -(1 / 2 : ℝ) * n := by
  cases n with
  | zero => simp [cutAmplitude]
  | succ k =>
      rw [cutAmplitude, equal_rank_cutoffs.{0}.2.2.2 _ _ _ _]
      simp [value, Nat.cast_succ]
      ring

private noncomputable def regulated (t : ℝ) (N : ℕ) : ℝ :=
  (∑ j ∈ range N,
      t ^ j * (cutAmplitude .aligned (j + 1) - cutAmplitude .aligned j)) +
    (∑ j ∈ range (8 * N),
      t ^ j * (cutAmplitude .opposed (j + 1) - cutAmplitude .opposed j))

private theorem regulated_eq (t : ℝ) (N : ℕ) :
    regulated t N = (3 * (∑ j ∈ range N, t ^ j) - ∑ j ∈ range (8 * N), t ^ j) / 2 := by
  unfold regulated
  have aligned (j : ℕ) : cutAmplitude .aligned (j+1) - cutAmplitude .aligned j = 3 / 2 := by
    rw [alignedAmplitude, alignedAmplitude, Nat.cast_add, Nat.cast_one]
    ring
  have opposed (j : ℕ) : cutAmplitude .opposed (j+1) - cutAmplitude .opposed j = -(1 / 2) := by
    rw [opposedAmplitude, opposedAmplitude, Nat.cast_add, Nat.cast_one]
    ring
  simp only [aligned, opposed, ← sum_mul]
  ring

private theorem sum_cutIncrements (r : Route) (n : ℕ) :
    (∑ j ∈ range n, (cutAmplitude r (j + 1) - cutAmplitude r j)) = cutAmplitude r n := by
  induction n with
  | zero => simp [cutAmplitude]
  | succ n ih => rw [sum_range_succ, ih]; ring

private theorem regulated_one (N : ℕ) : regulated 1 N = -(5 / 2 : ℝ) * N := by
  simp only [regulated, one_pow, one_mul]
  rw [sum_cutIncrements, sum_cutIncrements, alignedAmplitude, opposedAmplitude]
  push_cast
  ring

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
    have hcont : Continuous (fun t => regulated t N) := by
      unfold regulated
      exact (continuous_finsetSum _ (fun j _ => (continuous_id.pow j).mul continuous_const)).add
        (continuous_finsetSum _ (fun j _ => (continuous_id.pow j).mul continuous_const))
    have hZ : Tendsto (fun m : ℕ => regulated (q m) N) atTop (𝓝 (regulated 1 N)) :=
      hcont.continuousAt.tendsto.comp hq
    rw [regulated_one] at hZ
    simpa only [Function.comp_def, regulated_eq] using hZ
  · exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (show -(5 / 2 : ℝ) < 0 by norm_num)
