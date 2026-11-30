-- Prove2me | solution 1 for MetricTSPSublinear.lemma_8_1_regular_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:52:00.218137+00:00
-- url     : https://prove2.me/submissions/613f9b82-3a83-4ad9-93b8-8eabed66e5bc

import Mathlib

theorem solution {κ : Type} [DecidableEq κ] (Cells Reg Con : Finset κ) (w wB : κ → ℝ) (KS WB Ecore : ℝ)
    (hpart : Reg ∪ Con = Cells) (hdisj : Disjoint Reg Con)
    (hB : ∀ P, 0 ≤ wB P)
    (hcore : ∑ P ∈ Cells, (w P - wB P) = KS - WB)
    (hcon : ∑ P ∈ Con, w P ≤ Ecore) :
    KS - WB - Ecore ≤ ∑ P ∈ Reg, (w P - wB P) := by
  have hsplit : ∑ P ∈ Cells, (w P - wB P) = ∑ P ∈ Reg, (w P - wB P) + ∑ P ∈ Con, (w P - wB P) := by
    rw [← hpart, Finset.sum_union hdisj]
  have hc : ∑ P ∈ Con, (w P - wB P) ≤ ∑ P ∈ Con, w P :=
    Finset.sum_le_sum fun P _ => by linarith [hB P]
  linarith
