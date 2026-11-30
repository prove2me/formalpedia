-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.arborescence_polytope_singletons
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:03:11.711733+00:00
-- url     : https://prove2.me/submissions/80b87475-5ef4-4698-aa50-a97493e1636e

import Mathlib
import Theorems.hex_58.hex_45.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_count_identity
import Theorems.hex_a9.hex_e6.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_count_identity_root
import Theorems.hex_b6.hex_83.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_valid

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ)
    (hx : x ∈ arborescencePolytope G r) (v : Fin n) :
    (∀ e, G.tail e = v → G.head e = v → x e = 0) ∧
      ∑ e ∈ G.enteringArcs {v}, x e = if v = r then 0 else 1 := by
  have hv := arborescence_polytope_valid G r x hx
  have hfil : Finset.univ.filter (fun f => G.tail f ∈ ({v} : Finset (Fin n)) ∧
      G.head f ∈ ({v} : Finset (Fin n))) = Finset.univ.filter (fun f => G.tail f = v ∧ G.head f = v) := by
    ext e; simp
  have hnn1 : 0 ≤ ∑ e ∈ G.enteringArcs {v}, x e := Finset.sum_nonneg (fun e _ => (hv.1 e).1)
  have hnn2 : ∀ s : Finset (Fin m), 0 ≤ ∑ e ∈ s, x e := fun s => Finset.sum_nonneg (fun e _ => (hv.1 e).1)
  have key : ∑ e ∈ G.enteringArcs {v}, x e +
      ∑ e ∈ Finset.univ.filter (fun f => G.tail f = v ∧ G.head f = v), x e =
        if v = r then 0 else 1 := by
    by_cases hr : v = r
    · subst hr
      have h := arborescence_polytope_count_identity_root G v {v} (by simp) x hx
      rw [hfil] at h; simp at h ⊢; linarith
    · have h := arborescence_polytope_count_identity G r {v} (by simpa [eq_comm] using hr) x hx
      rw [hfil] at h; simp [hr] at h ⊢; linarith
  have hloop0 : ∑ e ∈ Finset.univ.filter (fun f => G.tail f = v ∧ G.head f = v), x e = 0 := by
    by_cases hr : v = r
    · have := hnn2 (Finset.univ.filter (fun f => G.tail f = v ∧ G.head f = v))
      rw [if_pos hr] at key; linarith
    · rw [if_neg hr] at key
      have h1 := hv.2.2.2.2 {v} ⟨by simp, by simpa [eq_comm] using hr⟩
      have := hnn2 (Finset.univ.filter (fun f => G.tail f = v ∧ G.head f = v))
      linarith
  refine ⟨fun e h1 h2 => ?_, by linarith⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => (hv.1 e).1)).1 hloop0 e (by simp [h1, h2])
  exact this
