-- Prove2me | solution 1 for WindTurbineReversalV2.quadratic_moment_duality_sound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:24:59.124289+00:00
-- url     : https://prove2.me/submissions/98f1c65c-9cc2-4587-a661-8c4377db8661

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
import Theorems.hex_93.hex_86.Thm_WindTurbineReversalV2_wSum_mono

open WindTurbineReversalV2

theorem solution (w v : Nat → Int) (D : Int → Int) (n : Nat)
    (lo hi l0 l1 l2 : Int)
    (hw : ∀ i, i < n → 0 ≤ w i)
    (hsupp : ∀ i, i < n → lo ≤ v i ∧ v i ≤ hi) :
    ((∀ x, lo ≤ x → x ≤ hi → D x ≤ l0 + l1 * x + l2 * x * x) →
      wSum w (fun i => D (v i)) n ≤
      l0 * totW w n + l1 * wSum w v n + l2 * wSum w (fun i => v i * v i) n) ∧
    ((∀ x, lo ≤ x → x ≤ hi → l0 + l1 * x + l2 * x * x ≤ D x) →
      l0 * totW w n + l1 * wSum w v n + l2 * wSum w (fun i => v i * v i) n ≤
      wSum w (fun i => D (v i)) n) := by
  have hquad_sum : wSum w (fun i => l0 + l1 * v i + l2 * v i * v i) n =
      l0 * totW w n + l1 * wSum w v n + l2 * wSum w (fun i => v i * v i) n := by
    induction n with
    | zero => simp [wSum, totW]
    | succ m ih => simp only [wSum, totW]; grind
  constructor
  · intro hdom
    rw [← hquad_sum]
    exact wSum_mono w (fun i => D (v i)) (fun i => l0 + l1 * v i + l2 * v i * v i) n hw
      (fun i hi' => hdom (v i) (hsupp i hi').1 (hsupp i hi').2)
  · intro hmin
    rw [← hquad_sum]
    exact wSum_mono w (fun i => l0 + l1 * v i + l2 * v i * v i) (fun i => D (v i)) n hw
      (fun i hi' => hmin (v i) (hsupp i hi').1 (hsupp i hi').2)
