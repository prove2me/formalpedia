-- Prove2me | solution 1 for Montgomery.k_eq_sum_through
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:11:31.634303+00:00
-- url     : https://prove2.me/submissions/fc82072b-ae82-4482-8e38-72ced1ae6e12

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Theorems.hex_49.hex_69.Thm_Montgomery_mem_cl_iff
public import Theorems.hex_d1.hex_c9.Thm_Montgomery_injOn_part_of_isClique


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hG : IsPartite G part) (I : Finset (Fin r)) {i : Fin r} (hi : i ∈ I) :
    k G part I = ∑ x ∈ P part i, #{K ∈ cl G part I | x ∈ K} := by
  unfold k
  rw [card_eq_sum_ones]
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun K hK => ?_
  rw [mem_cl_iff hG] at hK
  rw [← card_filter]
  rw [← hK.2] at hi
  obtain ⟨x, hxK, rfl⟩ := mem_image.1 hi
  symm
  rw [card_eq_one]
  refine ⟨x, ?_⟩
  ext y
  simp only [P, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨hy, hyK⟩
    exact injOn_part_of_isClique hG hK.1 hyK hxK hy
  · rintro rfl
    exact ⟨rfl, hxK⟩
end Montgomery
