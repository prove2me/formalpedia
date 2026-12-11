-- Prove2me | solution 1 for Mata2024.Bridges.stitchedStieltjesCDF
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:12:50.324401+00:00
-- url     : https://prove2.me/submissions/541e4eea-6118-4241-bbab-03a018bf8e79

import Theorems.hex_f9.hex_59.Thm_Mata2024_Bridges_stieltjesTranslatedSegment
import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (A : ℕ → StieltjesFunction ℝ) (hA : ∀ n t, t < 0 → A n t = 0)
    (τ : ℕ → ℝ) (hτ : StrictMono τ) (t : ℝ) (N : ℕ) (hN₁ : τ N ≤ t) (hN₂ : t < τ (N+1)) :
    let μ := Measure.sum (fun n => ((A n).measure.restrict (Iio (τ (n+1)-τ n))).map (fun s => τ n+s))
    μ (Iic t) = ENNReal.ofReal ((∑ n ∈ Finset.range N, leftLim (A n) (τ (n+1)-τ n)) +
      A N (t-τ N)) := by
  dsimp only
  let μ (n : ℕ) := ((A n).measure.restrict (Iio (τ (n+1)-τ n))).map (fun s => τ n+s)
  let F (n : ℕ) := leftLim (A n) (τ (n+1)-τ n)
  have hc (n : ℕ) := (Mata2024.Bridges.stieltjesTranslatedSegment (A n) (hA n)
    (τ n) (τ (n+1)) (hτ (Nat.lt_succ_self n))).2 t
  change Measure.sum μ (Iic t) = ENNReal.ofReal ((∑ n ∈ Finset.range N, F n)+A N (t-τ N))
  rw [Measure.sum_apply _ measurableSet_Iic]
  have hcut : (∑' n, μ n (Iic t)) = ∑ n ∈ Finset.range (N+1), μ n (Iic t) := by
    apply tsum_eq_sum
    intro n hn
    have HN : N+1 ≤ n := Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))
    have ht : t < τ n := hN₂.trans_le (hτ.monotone HN)
    have ht' : t < τ (n+1) := ht.trans (hτ (Nat.lt_succ_self n))
    have hc' : μ n (Iic t) = if t < τ (n+1) then ENNReal.ofReal (A n (t-τ n))
      else ENNReal.ofReal (F n) := hc n
    rw [hc',if_pos ht',hA n _ (sub_neg.mpr ht),ENNReal.ofReal_zero]
  have hleft (n : ℕ) (hn : n ∈ Finset.range N) : μ n (Iic t) = ENNReal.ofReal (F n) := by
    have HN : n+1 ≤ N := Nat.succ_le_iff.mpr (Finset.mem_range.mp hn)
    have H := (hτ.monotone HN).trans hN₁
    exact (hc n).trans (if_neg (not_lt.mpr H))
  have hfinish : μ N (Iic t) = ENNReal.ofReal (A N (t-τ N)) := (hc N).trans (if_pos hN₂)
  have hAn (n : ℕ) (s : ℝ) : 0 ≤ A n s := by
    let u := min (s-1) (-1)
    have hu : u < 0 := (min_le_right _ _).trans_lt (by norm_num)
    have hus : u ≤ s := (min_le_left _ _).trans (by linarith)
    exact hA n u hu ▸ (A n).mono hus
  have hFn (n : ℕ) : 0 ≤ F n := (hAn n (τ (n+1)-τ n-1)).trans
    ((A n).mono.le_leftLim (by linarith))
  rw [hcut,Finset.sum_range_succ,Finset.sum_congr rfl hleft,hfinish,
    ← ENNReal.ofReal_sum_of_nonneg (fun n _ => hFn n),
    ← ENNReal.ofReal_add (Finset.sum_nonneg (fun n _ => hFn n)) (hAn N _)]
