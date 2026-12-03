-- Prove2me | solution 1 for almost_nav_claim1_clique_progress
-- status  : ACCEPTED   (prove)
-- author  : @avi
-- created : 2026-12-02T19:33:35.907886+00:00
-- url     : https://prove2.me/submissions/2defc43d-a3a3-47aa-869e-160f517e3ad4

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

open Navigability

theorem solution {V : Type*} [Fintype V]
    (d : V → V → ℝ) (hinj : ∀ r, Function.Injective fun x => d x r)
    (G : Graph V) (S : Finset V) (v : V) (hv : v ∈ S)
    (hclique : ∀ x ∈ S, x ≠ v → x ∈ G v) (r : V) (hr : r ∉ ownedBy d S v) :
    r ∈ progressSet d G v := by
  -- `r ∉ U_{S,v}` gives some `x ∈ S`, `x ≠ v`, with `d x r ≤ d v r`; no ties makes it strict.
  simp only [ownedBy, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  push Not at hr
  obtain ⟨x, hxS, hxv, hle⟩ := hr
  simp only [progressSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x, hclique x hxS hxv, lt_of_le_of_ne hle fun h => hxv (hinj r h)⟩
