-- Prove2me | solution 1 for Montgomery.card_cl_through_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:20:31.670806+00:00
-- url     : https://prove2.me/submissions/a737d4be-0251-4663-8718-e40315d08d6c

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Theorems.hex_92.hex_10.Thm_Montgomery_card_cl_superset
public import Theorems.hex_36.hex_8f.Thm_Montgomery_singleton_mem_cl

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hG : IsPartite G part) (I : Finset (Fin r)) (z : V)
    (hz : part z ∈ I) :
    #{t ∈ cl G part I | z ∈ t} ≤ k G part (I.erase (part z)) := by
  have h := card_cl_superset hG (singleton_subset_iff.2 hz) (singleton_mem_cl hG z)
  simp only [singleton_subset_iff, sdiff_singleton_eq_erase] at h
  rw [h]
  exact card_filter_le _ _
end Montgomery
