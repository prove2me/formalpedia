-- Prove2me | solution 1 for Montgomery.sum_zPair_nbrIn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:18:56.549213+00:00
-- url     : https://prove2.me/submissions/697fb574-47d0-4daa-8be6-e0263e2c4003

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Theorems.hex_ef.hex_c2.Thm_Montgomery_nbrIn_subset
public import Theorems.hex_a8.hex_0a.Thm_Montgomery_zPair_eq_zero
public import Theorems.hex_b8.hex_ec.Thm_Montgomery_load_const
public import Theorems.hex_33.hex_76.Thm_Montgomery_vload_const
public import Theorems.hex_04.hex_b5.Thm_Montgomery_sum_load_part


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hG : IsPartite G part) {v : V} {i : Fin r} (hi : i ≠ part v) :
    ∑ u ∈ nbrIn G part v i, (zPair r G v u : ℝ) = zVert r G v := by
  have h := sum_load_part hG (fun _ => (1 : ℝ)) v i hi
  simp only [load_const, vload_const, one_mul] at h
  rw [← h]
  apply sum_subset (nbrIn_subset v i)
  intro u hu hnot
  simp only [nbrIn, P, mem_filter, mem_univ, true_and, not_and] at hu hnot
  have hne : v ≠ u := by
    rintro rfl
    exact hi hu.symm
  simp [zPair_eq_zero hne fun h => hnot h hu]
end Montgomery
