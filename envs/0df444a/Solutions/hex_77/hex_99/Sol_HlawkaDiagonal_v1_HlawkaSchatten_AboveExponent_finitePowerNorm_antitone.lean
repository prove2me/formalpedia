-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.finitePowerNorm_antitone
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T00:06:20.630838+00:00
-- url     : https://prove2.me/submissions/745d12c5-9480-44f5-a01a-c16b800c8880

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Mathlib.Analysis.MeanInequalitiesPow

open Finset NNReal ENNReal
namespace HlawkaDiagonal_v1
variable {ι : Type*} (s : Finset ι)
namespace NNReal
private theorem sum_rpow_le_rpow_sum (f : ι → ℝ≥0) {p : ℝ} (hp1 : 1 ≤ p) :
    ∑ i ∈ s, f i ^ p ≤ (∑ i ∈ s, f i) ^ p := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp_rw [Finset.sum_cons]
    exact (add_le_add (le_refl (f i ^ p)) ih).trans
      (_root_.NNReal.add_rpow_le_rpow_add (f i) (∑ j ∈ s, f j) hp1)

private theorem rpow_sum_rpow_le (f : ι → ℝ≥0) {p q : ℝ} (hp_pos : 0 < p) (hpq : p ≤ q) :
    (∑ i ∈ s, f i ^ q) ^ (1 / q) ≤ (∑ i ∈ s, f i ^ p) ^ (1 / p) := by
  have hq_pos := hp_pos.trans_le hpq
  have h := sum_rpow_le_rpow_sum s (fun i ↦ f i ^ p) ((one_le_div hp_pos).2 hpq)
  simp_rw [← _root_.NNReal.rpow_mul, mul_div_cancel₀ _ hp_pos.ne'] at h
  have hm := _root_.NNReal.rpow_le_rpow h (one_div_nonneg.mpr hq_pos.le)
  simpa only [← _root_.NNReal.rpow_mul, div_mul_div_cancel₀' hq_pos.ne'] using hm
end NNReal
namespace Real
private lemma rpow_sum_rpow_le {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) {p q : ℝ} (hp_pos : 0 < p)
    (hpq : p ≤ q) :
    (∑ i ∈ s, f i ^ q) ^ (1 / q) ≤ (∑ i ∈ s, f i ^ p) ^ (1 / p) := by
  simpa +contextual [hf, ← NNReal.coe_le_coe] using
    NNReal.rpow_sum_rpow_le s (fun i ↦ (f i).toNNReal) hp_pos hpq
end Real
end HlawkaDiagonal_v1

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaDiagonal_v1

theorem solution {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    AntitoneOn (fun p : ℝ => lpNorm p v) (Set.Ioi 0) := by
  classical
  intro p hp q _ hpq
  simpa only [lpNorm] using Real.rpow_sum_rpow_le
    (s := Finset.univ) (fun i _ => norm_nonneg (v i)) hp hpq
