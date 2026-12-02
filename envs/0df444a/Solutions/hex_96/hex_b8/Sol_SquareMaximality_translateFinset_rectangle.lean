-- Prove2me | solution 1 for SquareMaximality.translateFinset_rectangle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:41.734055+00:00
-- url     : https://prove2.me/submissions/b1aa4ab5-7084-4be0-9068-5add94cc0b2c

import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution (a b c d : ℤ) (r s : ℕ) :
    translateFinset c d (rectangle a b r s) =
      rectangle (a + c) (b + d) r s := by
  ext p
  constructor
  · intro hp
    rw [translateFinset, Finset.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simp [rectangle, pointTranslation] at hq ⊢
    omega
  · intro hp
    let q : Point := pointTranslation (-c) (-d) p
    have hq : q ∈ rectangle a b r s := by
      simp [q, rectangle] at hp ⊢
      omega
    have hpq : pointTranslation c d q = p := by
      rcases p with ⟨x, y⟩
      simp [q, pointTranslation]
    rw [← hpq]
    exact (mem_translateFinset c d (rectangle a b r s) q).2 hq
end SquareMaximality
