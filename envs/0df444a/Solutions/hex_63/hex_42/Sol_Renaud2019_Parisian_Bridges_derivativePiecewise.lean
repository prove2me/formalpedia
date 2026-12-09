-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.derivativePiecewise
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:57:51.297895+00:00
-- url     : https://prove2.me/submissions/76c2d85a-97d2-4e82-b0a6-179a8dfc0432

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Piecewise

open Filter Set
open scoped Topology
noncomputable section

open scoped Classical in
theorem solution (S : Set ℝ) (b : ℝ) (f g df dg : ℝ → ℝ)
    (hf : ∀ x ∈ S, HasDerivWithinAt f (df x) S x)
    (hg : ∀ x ∈ S, HasDerivWithinAt g (dg x) S x)
    (hval : b ∈ S → f b = g b) (hder : b ∈ S → df b = dg b) :
    ∀ x ∈ S, HasDerivWithinAt (fun y => if y ≤ b then f y else g y)
      (if x ≤ b then df x else dg x) S x := by
  classical
  intro x hx
  let F (z : ℝ) := if z ≤ b then f z else g z
  change HasDerivWithinAt F _ S x
  rcases lt_trichotomy x b with h | h | h
  · rw [if_pos h.le]
    apply (hf x hx).congr_of_eventuallyEq_of_mem _ hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
    exact if_pos (le_of_lt (show y < b from hy))
  · subst x
    rw [if_pos le_rfl]
    have hL : HasDerivWithinAt F (df b) (S ∩ Iic b) b :=
      ((hf b hx).mono inter_subset_left).congr (fun _ hz => if_pos hz.2)
        (if_pos le_rfl)
    have hR : HasDerivWithinAt F (df b) (S ∩ Ici b) b := by
      rw [hder hx]
      apply ((hg b hx).mono inter_subset_left).congr _ (by simpa only [F,if_pos le_rfl] using hval hx)
      intro y hy
      rcases (mem_Ici.mp hy.2).eq_or_lt with hEq | hby
      · subst y
        simpa only [F,if_pos le_rfl] using hval hx
      · exact if_neg hby.not_ge
    have hu : (S ∩ Iic b) ∪ (S ∩ Ici b) = S := by
      rw [← inter_union_distrib_left,Iic_union_Ici,inter_univ]
    simpa only [hu] using hL.union hR
  · rw [if_neg h.not_ge]
    apply (hg x hx).congr_of_eventuallyEq_of_mem _ hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with y hy
    exact if_neg (not_le_of_gt (show b < y from hy))
