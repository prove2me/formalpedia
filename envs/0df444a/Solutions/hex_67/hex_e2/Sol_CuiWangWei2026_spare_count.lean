-- Prove2me | solution 1 for CuiWangWei2026.spare_count
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:34:19.68463+00:00
-- url     : https://prove2.me/submissions/b44bab3c-8d9e-47a4-87e7-e878662f2e67

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib
open CuiWangWei2026

open Finset

theorem solution (m k : ℕ) (S : Finset (Fin m)) (B : Fin k → Finset (Fin m))
    (hdisj : Pairwise fun a b => Disjoint (B a) (B b)) (hsub : ∀ a, B a ⊆ S)
    (htwo : ∀ a, 2 ≤ (B a).card) :
    (S \ univ.biUnion B).card + 2 * k ≤ S.card := by
  have hU : Finset.univ.biUnion B ⊆ S := Finset.biUnion_subset.mpr (fun a _ => hsub a)
  have hc : (Finset.univ.biUnion B).card = ∑ a, (B a).card :=
    Finset.card_biUnion (fun a _ b _ hab => hdisj hab)
  have hs : ∑ a : Fin k, 2 ≤ ∑ a, (B a).card := Finset.sum_le_sum (fun a _ => htwo a)
  simp at hs
  have := Finset.card_sdiff_add_card_eq_card hU
  omega


