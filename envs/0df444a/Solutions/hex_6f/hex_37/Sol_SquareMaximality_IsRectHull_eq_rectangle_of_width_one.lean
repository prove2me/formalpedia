-- Prove2me | solution 1 for SquareMaximality.IsRectHull.eq_rectangle_of_width_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:10:52.023326+00:00
-- url     : https://prove2.me/submissions/6f1d5612-4043-4f1e-a574-7c395879e1b5

import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Theorems.hex_00.hex_89.Thm_SquareMaximality_walk_exists_second_eq_of_le
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph
namespace SquareMaximality
namespace IsRectHull
theorem _root_.solution
    {S : Finset Point} {s : ℕ}
    (hHull : IsRectHull S 0 0 1 s)
    (hconn : (inducedGrid S).Connected) :
    S = rectangle 0 0 1 s := by
  apply Finset.Subset.antisymm hHull.2.2.1
  intro p hpRect
  obtain ⟨bottom, hbottomS, hbottomY⟩ := hHull.2.2.2.2.2.1
  obtain ⟨top, htopS, htopY⟩ := hHull.2.2.2.2.2.2
  let u : {q : Point // q ∈ S} := ⟨bottom, hbottomS⟩
  let v : {q : Point // q ∈ S} := ⟨top, htopS⟩
  obtain ⟨w⟩ := hconn u v
  have hu : u.1.2 ≤ p.2 := by
    have hp := hpRect
    simp [rectangle] at hp
    simp [u, hbottomY]
    omega
  have hv : p.2 ≤ v.1.2 := by
    have hp := hpRect
    simp [rectangle] at hp
    simp [v, htopY]
    omega
  obtain ⟨q, _hqSupport, hqY⟩ := walk_exists_second_eq_of_le w p.2 hu hv
  have hqRect := hHull.2.2.1 q.2
  have hqp : q.1 = p := by
    apply Prod.ext
    · simp [rectangle] at hpRect hqRect
      omega
    · exact hqY
  rw [← hqp]
  exact q.2
end IsRectHull
end SquareMaximality
