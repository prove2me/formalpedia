-- Prove2me | solution 1 for MindUploadingTheory.mut33_time_change_with_all_delays
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T21:06:27.528803+00:00
-- url     : https://prove2.me/submissions/745db9b7-6100-4cb1-a5d6-d027501dd2de

import Definitions.hex_91.hex_e1.Def_MUT_DelaySynchronization
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
open scoped BigOperators
open Set Filter
open MindUploadingTheory

theorem solution {n : ℕ} {E Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (hk : 0 < k) (f : E → (Fin n → E) → Z → E)
    (τ : Fin n → ℝ) (hτ : ∀ i, 0 ≤ τ i) (u : ℝ → Z) (x : ℝ → E) :
    MUT_MultiDelayPath k f τ u x ↔
      MUT_MultiDelayPath 1 f (fun i => k*τ i)
        (fun s => u (s/k)) (fun s => x (s/k)) := by
  have hk0 : k ≠ 0 := hk.ne'
  constructor
  · rintro ⟨hc, hd⟩
    refine ⟨hc.comp (continuous_id.div_const k), ?_⟩
    intro s hs
    have hpos : 0 < s / k := div_pos hs hk
    have h1 := hd (s / k) hpos
    have h2 : HasDerivAt (fun s : ℝ => s / k) (1 / k) s := by
      simpa using (hasDerivAt_id s).div_const k
    have h3 := h1.scomp s h2
    have e1 : (fun i => (fun s => x (s / k)) (s - k * τ i)) = fun i => x (s / k - τ i) := by
      funext i; congr 1; field_simp
    simp only [one_smul]
    rw [e1]
    have e2 : (1 / k) • k • f (x (s / k)) (fun i => x (s / k - τ i)) (u (s / k))
        = f (x (s / k)) (fun i => x (s / k - τ i)) (u (s / k)) := by
      rw [smul_smul]; field_simp; simp
    rw [← e2]
    exact h3
  · rintro ⟨hc, hd⟩
    have ex : x = fun t => (fun s => x (s / k)) (k * t) := by
      funext t; congr 1; field_simp
    refine ⟨?_, ?_⟩
    · rw [ex]; exact hc.comp (continuous_const.mul continuous_id)
    intro t ht
    have h1 := hd (k * t) (mul_pos hk ht)
    have h2 : HasDerivAt (fun t : ℝ => k * t) k t := by
      simpa using (hasDerivAt_id t).const_mul k
    have h3 := h1.scomp t h2
    simp only [one_smul] at h3
    have e0 : k * t / k = t := by field_simp
    have e1 : (fun i => x ((k * t - k * τ i) / k)) = fun i => x (t - τ i) := by
      funext i; congr 1; field_simp
    simp only [e0, e1] at h3
    have ef : ((fun s => x (s / k)) ∘ HMul.hMul k) = x := by
      funext t; simp only [Function.comp]; congr 1; field_simp
    rw [ef] at h3
    exact h3


