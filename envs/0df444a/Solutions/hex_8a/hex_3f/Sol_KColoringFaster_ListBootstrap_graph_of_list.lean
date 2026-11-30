-- Prove2me | solution 1 for KColoringFaster.ListBootstrap.graph_of_list
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:55:36.421297+00:00
-- url     : https://prove2.me/submissions/2a41df1a-c14c-4640-bb2d-2ed7e4ea865a

import Definitions.hex_c8.hex_ef.Def_KCF_GL_C

open Classical

open KColoringFaster.ListBootstrap in
theorem solution (k : ℕ) (T : ℕ → ℝ) (ηY ηN : ℕ → ℝ) (hT : ∀ n, 1 ≤ T n)
    (h : RandDecides encList ListInstance.n (MaxListLE k) ListColorable (fun I => T I.n) ηY ηN) :
    RandDecides encGraph GraphInstance.n (fun _ => True) (GraphInstance.KColorable k)
      (fun g => T g.n) ηY ηN := graph_of_list_aux k T ηY ηN hT h
