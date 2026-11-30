-- Prove2me | solution 1 for Montgomery.k_eq_sum_ext
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:20:32.33242+00:00
-- url     : https://prove2.me/submissions/edba6054-3e6c-4bf0-b86a-de8ac7c0df5e

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Theorems.hex_92.hex_10.Thm_Montgomery_card_cl_superset
public import Theorems.hex_36.hex_8f.Thm_Montgomery_singleton_mem_cl
public import Theorems.hex_6c.hex_35.Thm_Montgomery_k_eq_sum_through

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hG : IsPartite G part) (I : Finset (Fin r)) {i : Fin r} (hi : i ∈ I) :
    k G part I = ∑ t ∈ cl G part (I.erase i), #(ext G part t i) := by
  rw [k_eq_sum_through hG I hi]
  have h : ∀ x ∈ P part i, #{K ∈ cl G part I | x ∈ K} =
      #{T ∈ cl G part (I.erase i) | ∀ t ∈ T, G.Adj x t} := by
    intro x hx
    have hx' : part x = i := by simpa [P] using hx
    have := card_cl_superset hG (singleton_subset_iff.2 (hx' ▸ hi)) (singleton_mem_cl hG x)
    simpa only [singleton_subset_iff, mem_singleton, forall_eq, sdiff_singleton_eq_erase,
      hx'] using this
  rw [sum_congr rfl h]
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  simp only [ext, card_filter, G.adj_comm]
end Montgomery
