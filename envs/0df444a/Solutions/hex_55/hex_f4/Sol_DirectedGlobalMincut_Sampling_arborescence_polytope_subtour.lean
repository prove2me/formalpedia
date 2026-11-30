-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.arborescence_polytope_subtour
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:48:15.619677+00:00
-- url     : https://prove2.me/submissions/53e5dac3-cecb-4470-a327-b24a67128bb9

import Mathlib
import Theorems.hex_58.hex_45.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_count_identity
import Theorems.hex_a9.hex_e6.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_count_identity_root
import Theorems.hex_b6.hex_83.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_valid

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ)
    (hx : x ∈ arborescencePolytope G r) (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∑ e ∈ Finset.univ.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S), x e ≤ (S.card : ℝ) - 1 ∧
      (r ∉ S → ∑ e ∈ G.enteringArcs S, x e ≤ (S.card : ℝ)) := by
  have hv := arborescence_polytope_valid G r x hx
  have hnn : 0 ≤ ∑ e ∈ G.enteringArcs S, x e :=
    Finset.sum_nonneg (fun e _ => (hv.1 e).1)
  have hin : 0 ≤ ∑ e ∈ Finset.univ.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S), x e :=
    Finset.sum_nonneg (fun e _ => (hv.1 e).1)
  by_cases hr : r ∈ S
  · have h := arborescence_polytope_count_identity_root G r S hr x hx
    exact ⟨by linarith, fun h' => absurd hr h'⟩
  · have h := arborescence_polytope_count_identity G r S hr x hx
    have h1 := hv.2.2.2.2 S ⟨hS, hr⟩
    exact ⟨by linarith, fun _ => by linarith⟩
