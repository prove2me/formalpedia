-- Prove2me | solution 1 for MindUploadingTheory.replacement_order_error
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T02:08:21.350267+00:00
-- url     : https://prove2.me/submissions/806e1738-b718-4e0b-9509-584fe0d46886

import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_d0.hex_13.Def_MUT_ReplacementWords

open MindUploadingTheory
open scoped BigOperators

private theorem swap_bound {X I : Type} [MetricSpace X]
    (R : I → X → X) (hnonexp : ∀ i x y, dist (R i x) (R i y) ≤ dist x y)
    (i j : I) (κ : ℝ) (hcomm : ∀ x, dist (R i (R j x)) (R j (R i x)) ≤ κ)
    (pre post : List I) (x : X) :
    dist (replacementEval R (pre ++ (i :: j :: post)) x)
      (replacementEval R (pre ++ (j :: i :: post)) x) ≤ κ := by
  induction pre with
  | nil =>
    simpa [replacementEval] using hcomm (replacementEval R post x)
  | cons k pre ih =>
    exact (hnonexp k _ _).trans ih

set_option linter.unusedVariables false in
theorem solution {X I : Type} [MetricSpace X]
    (R : I → X → X) (κ : I → I → ℝ)
    (hnonexp : ∀ i x y, dist (R i x) (R i y) ≤ dist x y)
    (hκ : ∀ i j, 0 ≤ κ i j)
    (hcomm : ∀ i j x, dist (R i (R j x)) (R j (R i x)) ≤ κ i j)
    (words : ℕ → List I) (N : ℕ) (left right : Fin N → I)
    (hsteps : ∀ t : Fin N,
      replacementSwap (words t.val) (words (t.val + 1)) (left t) (right t))
    (x : X) :
    dist (replacementEval R (words 0) x)
      (replacementEval R (words N) x) ≤
        ∑ t : Fin N, κ (left t) (right t) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hp := ih (fun i => left i.castSucc) (fun i => right i.castSucc)
      (fun i => hsteps i.castSucc)
    have hf := hsteps (Fin.last N)
    obtain ⟨pre, post, hpre, hpost⟩ := hf
    have hl : dist (replacementEval R (words N) x)
        (replacementEval R (words (N+1)) x) ≤ κ (left (Fin.last N)) (right (Fin.last N)) := by
      change words N = _ at hpre
      change words (N+1) = _ at hpost
      rw [hpre, hpost]
      exact swap_bound R hnonexp _ _ _ (hcomm _ _) pre post x
    rw [Fin.sum_univ_castSucc]
    exact (dist_triangle _ (replacementEval R (words N) x) _).trans (add_le_add hp hl)
