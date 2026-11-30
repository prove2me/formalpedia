-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.global_min_cuts_no_crossing_arcs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:11:58.473662+00:00
-- url     : https://prove2.me/submissions/5dd432ed-f6ab-4917-9af2-ac3cbecda2f9

import Mathlib
import Theorems.hex_e8.hex_b8.Thm_DirectedGlobalMincut_Sampling_in_cut_submodular_identity
import Theorems.hex_4d.hex_33.Thm_DirectedGlobalMincut_Sampling_global_min_cuts_uncross

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (A B : Finset (Fin n)) (hA : IsMinimumCut G w A) (hB : IsMinimumCut G w B)
    (hne : (A ∩ B).Nonempty) (hnu : A ∪ B ≠ Finset.univ) :
    ∀ e ∈ G.arcs, ((G.tail e ∈ A \ B ∧ G.head e ∈ B \ A) ∨
      (G.tail e ∈ B \ A ∧ G.head e ∈ A \ B)) → w e = 0 := by
  have hid := in_cut_submodular_identity G w A B
  obtain ⟨hI, hU⟩ := global_min_cuts_uncross G w hw A B hA hB hne hnu
  have h1 : cutWeight G w A ≤ cutWeight G w (A ∩ B) := hA.2 _ hI.1
  have h2 : cutWeight G w B ≤ cutWeight G w (A ∪ B) := hB.2 _ hU.1
  have hz : ∑ e ∈ G.arcs.filter (fun e => (G.tail e ∈ A \ B ∧ G.head e ∈ B \ A) ∨
      (G.tail e ∈ B \ A ∧ G.head e ∈ A \ B)), w e = 0 := by
    have hnn : 0 ≤ ∑ e ∈ G.arcs.filter (fun e => (G.tail e ∈ A \ B ∧ G.head e ∈ B \ A) ∨
      (G.tail e ∈ B \ A ∧ G.head e ∈ A \ B)), w e := Finset.sum_nonneg fun e _ => hw e
    linarith
  intro e he hc
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => hw e)).1 hz e
    (Finset.mem_filter.2 ⟨he, hc⟩)
