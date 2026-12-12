-- Prove2me | solution 1 for QuditBH.even_matching_disjoint_mixed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:01:49.505709+00:00
-- url     : https://prove2.me/submissions/40f11ee7-9466-44d7-a6e3-ca0c23fa4bca

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3
import Theorems.hex_f7.hex_7a.Thm_QuditBH_mod_add_cancel_left

open QuditBH

theorem solution (r u v : Nat)
    (hu : u < 2 * r - 1) (hv : v < 2 * r - 1) (huv : u ≠ v) :
    evenEdgeColor (2 * r) u (2 * r - 1) ≠ evenEdgeColor (2 * r) u v := by
  unfold evenEdgeColor
  have hv_ne : v ≠ 2 * r - 1 := by omega
  simp only [↓reduceIte, hv_ne]
  intro h
  have h2u : 2 * u = u + u := by omega
  rw [h2u] at h
  have heq := mod_add_cancel_left (2 * r - 1) u u v hu hv h
  exact huv heq
