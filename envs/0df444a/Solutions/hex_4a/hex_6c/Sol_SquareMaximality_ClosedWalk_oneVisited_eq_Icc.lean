-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.oneVisited_eq_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:35:27.408306+00:00
-- url     : https://prove2.me/submissions/114f9bd1-85fc-44f8-b333-710d51d321a8

import Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Theorems.hex_cd.hex_d3.Thm_SquareMaximality_ClosedWalk_between_min_max_mem_oneVisited
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_le
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.signValue_not
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n : ℕ} (γ : OneWord n) :
    oneVisited γ = Finset.Icc
      ((oneVisited γ).min' (oneVisited_nonempty γ))
      ((oneVisited γ).max' (oneVisited_nonempty γ)) := by
  ext k
  simp only [Finset.mem_Icc]
  constructor
  · intro hk
    exact ⟨Finset.min'_le _ k hk, Finset.le_max' _ k hk⟩
  · rintro ⟨hlo, hhi⟩
    exact between_min_max_mem_oneVisited γ k hlo hhi
end SquareMaximality.ClosedWalk
