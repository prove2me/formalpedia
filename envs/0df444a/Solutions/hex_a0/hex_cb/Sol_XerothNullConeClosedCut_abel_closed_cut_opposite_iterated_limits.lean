-- Prove2me | solution 1 for XerothNullConeClosedCut.abel_closed_cut_opposite_iterated_limits
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T01:26:59.540582+00:00
-- url     : https://prove2.me/submissions/2a7c2044-7ea1-41de-8a97-b0ab38c59d52

import Mathlib

open Finset Filter Topology

theorem solution :
    let q : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 2)
    let S : ℕ → ℕ → ℝ := fun m N => ∑ j ∈ range N, (q m)^j
    let Z : ℕ → ℕ → ℝ := fun m N => (3 * S m N - S m (8*N))/2
    (∀ m, Tendsto (Z m) atTop (𝓝 ((m:ℝ)+2))) ∧
    (∀ N, Tendsto (fun m => Z m N) atTop (𝓝 (-(5/2:ℝ)*N))) ∧
    Tendsto (fun m : ℕ => (m:ℝ)+2) atTop atTop ∧
    Tendsto (fun N : ℕ => -(5/2:ℝ)*N) atTop atBot := by
  intro q S Z
  have shift : Tendsto (fun n : ℕ => n+2) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ n+2 by omega) tendsto_id
  have qlim : Tendsto q atTop (𝓝 1) := by
    have hbase : Tendsto (fun n : ℕ => (1:ℝ)/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have h : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+2)) atTop (𝓝 0) := by
      convert hbase.comp shift using 1; funext n; simp
    simpa [q] using (tendsto_const_nhds (x:=(1:ℝ))).sub h
  have full (m : ℕ) : Tendsto (S m) atTop (𝓝 ((m:ℝ)+2)) := by
    have hden : 0 < (m:ℝ)+2 := by positivity
    have h0 : 0 ≤ q m := by
      dsimp [q]
      rw [sub_nonneg,div_le_one hden]
      linarith [Nat.cast_nonneg (α:=ℝ) m]
    have h1 : q m < 1 := by
      dsimp [q]
      exact sub_lt_self _ (one_div_pos.mpr hden)
    have hgeom := (hasSum_geometric_of_lt_one h0 h1).tendsto_sum_nat
    have form : (1 - q m)⁻¹ = (m:ℝ)+2 := by simp [q]
    simpa only [form,S] using hgeom
  have finiteCut (k : ℕ) : Tendsto (fun m => S m k) atTop (𝓝 (k:ℝ)) := by
    change Tendsto (fun m => ∑ j ∈ range k, q m ^ j) atTop (𝓝 _)
    simpa using (tendsto_finsetSum (range k) (fun i _ => qlim.pow i))
  have eight : Tendsto (fun N : ℕ => 8*N) atTop atTop := tendsto_atTop_mono (fun N => show N≤8*N by omega) tendsto_id
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    have h := (((tendsto_const_nhds (x:=(3:ℝ))).mul (full m)).sub ((full m).comp eight)).div_const 2
    convert h using 1 <;> simp [Z,Function.comp_def] <;> ring
  · intro N
    have h := (((tendsto_const_nhds (x:=(3:ℝ))).mul (finiteCut N)).sub (finiteCut (8*N))).div_const 2
    convert h using 1 <;> simp [Z] <;> ring
  · exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  · simpa using (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop_of_neg (show -(5/2:ℝ)<0 by norm_num)
