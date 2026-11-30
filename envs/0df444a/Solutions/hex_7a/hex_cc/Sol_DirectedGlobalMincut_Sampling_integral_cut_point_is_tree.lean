-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.integral_cut_point_is_tree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:45:12.442794+00:00
-- url     : https://prove2.me/submissions/dd3c845b-1250-4d23-8530-2aa9a0b9bb5a

import Mathlib
import Theorems.hex_b0.hex_c1.Thm_DirectedGlobalMincut_Sampling_tree_exists_iff_cuts
import Theorems.hex_0d.hex_e3.Thm_DirectedGlobalMincut_Sampling_tree_card

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (f : Fin m → ℕ)
    (hf : ∑ e, f e = n - 1)
    (hc : ∀ S, IsRootedCut r S → 1 ≤ ∑ e ∈ G.enteringArcs S, f e) :
    ∃ R, IsTree G r R ∧ ∀ e, f e = if e ∈ R then 1 else 0 := by
  let G' : Graph n m := ⟨G.tail, G.head, G.arcs.filter (fun e => f e ≠ 0)⟩
  have hcut' : ∀ S, IsRootedCut r S → 1 ≤ (G'.enteringArcs S).card := by
    intro S hS
    have h1 := hc S hS
    obtain ⟨e, he, hfe⟩ : ∃ e ∈ G.enteringArcs S, f e ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [Finset.sum_eq_zero hcon] at h1
      omega
    apply Finset.card_pos.2
    refine ⟨e, ?_⟩
    simp only [Digraph.enteringArcs, Finset.mem_filter, G'] at he ⊢
    exact ⟨⟨he.1, hfe⟩, he.2⟩
  obtain ⟨R, A, hAv, hAr, hAa⟩ := (tree_exists_iff_cuts G' r).2 hcut'
  have hsupp : ∀ e ∈ R, f e ≠ 0 := by
    intro e he
    rw [← hAa] at he
    have := A.arcs_subset he
    simp only [G', Finset.mem_filter] at this
    exact this.2
  let B : Arborescence G :=
    { verts := A.verts
      arcs := A.arcs
      root := A.root
      arcs_subset := fun a ha => (Finset.mem_filter.1 (A.arcs_subset ha)).1
      tail_mem := A.tail_mem
      head_mem := A.head_mem
      root_mem := A.root_mem
      root_inDeg := A.root_inDeg
      inDeg_one := A.inDeg_one
      reach := A.reach }
  have hR : IsTree G r R := ⟨B, hAv, hAr, hAa⟩
  refine ⟨R, hR, ?_⟩
  have hRc := (tree_card G r R hR).1
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => e ∈ R) f
  have hfR : Finset.univ.filter (fun e => e ∈ R) = R := by ext; simp
  rw [hfR, hf] at hsplit
  have hge : R.card ≤ ∑ e ∈ R, f e := by
    have := Finset.card_nsmul_le_sum R f 1 (fun e he => Nat.one_le_iff_ne_zero.2 (hsupp e he))
    simpa using this
  have hrest : ∑ e ∈ Finset.univ.filter (fun e => e ∉ R), f e = 0 := by omega
  have hRsum : ∑ e ∈ R, f e = ∑ e ∈ R, 1 := by simp; omega
  intro e
  by_cases he : e ∈ R
  · rw [if_pos he]
    have hle : ∀ i ∈ R, 1 ≤ f i := fun i hi => Nat.one_le_iff_ne_zero.2 (hsupp i hi)
    exact ((Finset.sum_eq_sum_iff_of_le hle).1 hRsum.symm e he).symm
  · rw [if_neg he]
    exact (Finset.sum_eq_zero_iff.1 hrest) e (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)
