-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.arborescence_polytope_eq_cut_polytope_inter
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:46:06.16403+00:00
-- url     : https://prove2.me/submissions/481a5279-dde1-4f41-b434-71a072d00c64

import Mathlib
import Theorems.hex_9b.hex_17.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_subset_cut_polytope
import Theorems.hex_8f.hex_b3.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_mass_iff

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (x : Fin m → ℝ) :
    x ∈ arborescencePolytope G r ↔
      ((∀ e, 0 ≤ x e) ∧ ∑ e, x e = (n : ℝ) - 1 ∧
        ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + x e) S) ∧
      ∀ S, IsRootedCut r S → 1 ≤ ∑ e ∈ G.enteringArcs S, x e := by
  constructor
  · intro hx
    exact ⟨arborescence_polytope_subset_cut_polytope G r T hT x hx,
      ((arborescence_polytope_mass_iff G r x).1 hx).2.2⟩
  · rintro ⟨⟨h0, htot, -⟩, hcut⟩
    exact (arborescence_polytope_mass_iff G r x).2 ⟨h0, htot, hcut⟩
