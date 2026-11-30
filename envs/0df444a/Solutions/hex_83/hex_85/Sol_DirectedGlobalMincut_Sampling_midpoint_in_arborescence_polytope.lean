-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.midpoint_in_arborescence_polytope
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:56:40.517605+00:00
-- url     : https://prove2.me/submissions/840dec72-a4fa-4232-a9b3-34e0516698b1

import Mathlib
import Theorems.hex_0b.hex_fd.Thm_DirectedGlobalMincut_Sampling_cut_polytope_indegree
import Theorems.hex_65.hex_6f.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_iff

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace MAP

variable {n m : ℕ}

theorem main (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (h : Fin m → ℝ) (h0 : ∀ e, 0 ≤ h e) (htot : ∑ e, h e = (n : ℝ) - 1)
    (hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) :
    (fun e => (incidence T e + h e) / 2) ∈ arborescencePolytope G r := by
  obtain ⟨hin, hroot, harc, _⟩ := cut_polytope_indegree G r T hT h h0 htot hcut
  have hnoroot : ∀ a ∈ T, G.head a ≠ r := by
    obtain ⟨A, hv, hr, ha⟩ := hT
    subst hr ha
    exact A.root_inDeg
  have huniq : ∀ v, v ≠ r → ∃! a, a ∈ T ∧ G.head a = v := by
    obtain ⟨A, hv, hr, ha⟩ := hT
    subst hr ha
    exact fun v hv' => A.inDeg_one v (by simp [hv]) hv'
  have hsub : T ⊆ G.arcs := by
    obtain ⟨A, hv, hr, ha⟩ := hT
    subst hr ha
    exact A.arcs_subset
  have inc0 : ∀ e, 0 ≤ incidence T e := fun e => by unfold incidence; split_ifs <;> norm_num
  rw [arborescence_polytope_iff]
  refine ⟨fun e => by have := h0 e; have := inc0 e; positivity, ?_, ?_⟩
  · intro v
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    have hTv : ∑ e ∈ Finset.univ.filter (fun e => G.head e = v), incidence T e =
        if v = r then 0 else 1 := by
      unfold incidence
      rw [Finset.sum_boole]
      split_ifs with hv
      · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he heT
        rw [Finset.mem_filter] at he
        exact hnoroot e heT (he.2.trans hv)
      · obtain ⟨a, ⟨haT, hav⟩, hau⟩ := huniq v hv
        have : (Finset.univ.filter (fun e => G.head e = v)).filter (fun e => e ∈ T) = {a} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩; exact hau e ⟨h2, h1⟩
          · rintro rfl; exact ⟨hav, haT⟩
        rw [this]; simp
    have hhv : ∑ e ∈ Finset.univ.filter (fun e => G.head e = v), h e =
        if v = r then 0 else 1 := by
      split_ifs with hv
      · exact Finset.sum_eq_zero (fun e he => hroot e ((Finset.mem_filter.1 he).2.trans hv))
      · rw [← hin v hv]
        symm
        apply Finset.sum_subset
        · intro e he
          rw [Finset.mem_filter] at he ⊢
          exact ⟨Finset.mem_univ _, he.2⟩
        · intro e he hne
          rw [Finset.mem_filter] at he hne
          exact harc e (fun ha => hne ⟨ha, he.2⟩)
    rw [hTv, hhv]
    split_ifs <;> norm_num
  · intro S hS
    have := hcut S hS
    unfold cutWeight at this
    rw [← Finset.sum_div]
    linarith

end MAP

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (h : Fin m → ℝ) (h0 : ∀ e, 0 ≤ h e) (htot : ∑ e, h e = (n : ℝ) - 1)
    (hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) :
    (fun e => (incidence T e + h e) / 2) ∈ arborescencePolytope G r :=
  MAP.main G r T hT h h0 htot hcut
