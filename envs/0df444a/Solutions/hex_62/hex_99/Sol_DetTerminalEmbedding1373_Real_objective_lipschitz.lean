-- Prove2me | solution 1 for DetTerminalEmbedding1373.Real.objective_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T17:07:53.000622+00:00
-- url     : https://prove2.me/submissions/6c4affae-27e3-4cc8-a69b-de8c08580848

import Definitions.hex_b6.hex_27.Def_DetTerminalEmbedding1373_Real_solver

set_option autoImplicit false
open scoped ENNReal

namespace DetTerminalEmbedding1373.Real

private lemma abs_max_sub_max_le (a b c d : ℝ) :
    |max a b - max c d| ≤ max |a - c| |b - d| := by
  have ha := abs_le.mp (le_max_left |a - c| |b - d|)
  have hb := abs_le.mp (le_max_right |a - c| |b - d|)
  rw [abs_le]
  constructor
  · have h1 : c ≤ max a b + max |a - c| |b - d| := by linarith [le_max_left a b]
    have h2 : d ≤ max a b + max |a - c| |b - d| := by linarith [le_max_right a b]
    linarith [max_le h1 h2]
  · have h1 : a ≤ max c d + max |a - c| |b - d| := by linarith [le_max_left c d]
    have h2 : b ≤ max c d + max |a - c| |b - d| := by linarith [le_max_right c d]
    linarith [max_le h1 h2]

private lemma abs_foldl_max_sub_le {ι : Type*} (l : List ι) (f g : ι → ℝ) (M : ℝ)
    (hfg : ∀ i ∈ l, |f i - g i| ≤ M) (b1 b2 : ℝ) (hb : |b1 - b2| ≤ M) :
    |l.foldl (fun b i => max b (f i)) b1 - l.foldl (fun b i => max b (g i)) b2| ≤ M := by
  induction l generalizing b1 b2 with
  | nil => exact hb
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine ih (fun i hi => hfg i (List.mem_cons_of_mem x hi)) _ _ ?_
    exact (abs_max_sub_max_le b1 (f x) b2 (g x)).trans
      (max_le hb (hfg x List.mem_cons_self))

end DetTerminalEmbedding1373.Real

theorem solution {N m : ℕ} (_hN : 0 < N)
    (a : Fin N → DetTerminalEmbedding1373.Real.E m) (c : Fin N → ℝ) (ha : ∀ i, ‖a i‖ ≤ 2) :
    ∀ w v : DetTerminalEmbedding1373.Real.E m,
      |DetTerminalEmbedding1373.Real.objective a c w -
        DetTerminalEmbedding1373.Real.objective a c v| ≤ 2 * ‖w - v‖ := by
  intro w v
  unfold DetTerminalEmbedding1373.Real.objective
  refine DetTerminalEmbedding1373.Real.abs_foldl_max_sub_le _ _ _ (2 * ‖w - v‖)
    (fun i _ => ?_) 0 0 (by simp)
  have h1 : |(|inner ℝ w (a i) - c i| - |inner ℝ v (a i) - c i|)| ≤
      |(inner ℝ w (a i) - c i) - (inner ℝ v (a i) - c i)| := abs_abs_sub_abs_le _ _
  have h2 : (inner ℝ w (a i) - c i) - (inner ℝ v (a i) - c i) = inner ℝ (w - v) (a i) := by
    rw [inner_sub_left]; ring
  have h3 : |inner ℝ (w - v) (a i)| ≤ ‖w - v‖ * ‖a i‖ := abs_real_inner_le_norm _ _
  have h4 : ‖w - v‖ * ‖a i‖ ≤ 2 * ‖w - v‖ := by nlinarith [ha i, norm_nonneg (w - v)]
  linarith [h2 ▸ h1]
