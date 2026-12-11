-- Prove2me | solution 1 for WindTurbineReversalV2.weighted_cauchy_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:07:46.83118+00:00
-- url     : https://prove2.me/submissions/9043b0ea-1e05-4ac9-98df-a24d13c570cc

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
import Theorems.hex_ea.hex_47.Thm_WindTurbineReversalV2_sq_nonneg
import Theorems.hex_8e.hex_aa.Thm_WindTurbineReversalV2_wSum_const
import Theorems.hex_93.hex_86.Thm_WindTurbineReversalV2_wSum_mono
import Theorems.hex_6a.hex_0b.Thm_WindTurbineReversalV2_wSum_quad_expand

open WindTurbineReversalV2

theorem solution (w x : Nat → Int) (n : Nat) (hw : ∀ i, i < n → 0 ≤ w i) :
    wSum w x n * wSum w x n ≤ totW w n * wSum w (fun i => x i * x i) n := by
  induction n with
  | zero => simp [wSum, totW]
  | succ n ih =>
    simp only [wSum, totW]
    have h1 := ih (fun i hi => hw i (by omega))
    have hwn := hw n (by omega)
    have hdiff : 0 ≤ wSum w (fun i => (x i - x n) * (x i - x n)) n := by
      have h0 : wSum w (fun _ => (0 : Int)) n = 0 := by rw [wSum_const]; grind
      rw [← h0]
      exact wSum_mono w (fun _ => 0) (fun i => (x i - x n) * (x i - x n)) n
        (fun i hi => hw i (by omega)) (fun i _ => sq_nonneg (x i - x n))
    have hexp := wSum_quad_expand w x (x n) n
    have hmul := Int.mul_nonneg hwn hdiff
    rw [hexp] at hmul
    have hid :
        (totW w n + w n) * (wSum w (fun i => x i * x i) n + w n * (x n * x n)) -
        (wSum w x n + w n * x n) * (wSum w x n + w n * x n) =
        (totW w n * wSum w (fun i => x i * x i) n - wSum w x n * wSum w x n) +
        w n * (wSum w (fun i => x i * x i) n - 2 * x n * wSum w x n + totW w n * (x n * x n)) := by
      grind
    omega
