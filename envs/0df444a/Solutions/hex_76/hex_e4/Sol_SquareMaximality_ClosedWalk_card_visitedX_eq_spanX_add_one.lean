-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.card_visitedX_eq_spanX_add_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:38:46.097277+00:00
-- url     : https://prove2.me/submissions/b1ec1a9f-1d30-4435-beb3-8960d64b28c2

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
import Theorems.hex_f1.hex_91.Thm_SquareMaximality_ClosedWalk_visitedX_eq_Icc
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
import Theorems.hex_c5.hex_a9.Thm_SquareMaximality_ClosedWalk_reflectXAt_involutive
import Theorems.hex_9a.hex_53.Thm_SquareMaximality_ClosedWalk_reflectXStep_involutive
import Theorems.hex_ad.hex_be.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_fst
import Theorems.hex_2c.hex_74.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_snd
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_le
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_fst
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_snd
attribute [local simp] SquareMaximality.ClosedWalk.signValue_not
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply


section
set_option autoImplicit false
namespace SquareMaximality
namespace ClosedWalk
private theorem min_visitedX_nonpos {n : ℕ} (ω : Word n) :
    (visitedX ω).min' (visitedX_nonempty ω) ≤ 0 :=
  Finset.min'_le _ 0 (zero_mem_visitedX ω)
private theorem max_visitedX_nonneg {n : ℕ} (ω : Word n) :
    0 ≤ (visitedX ω).max' (visitedX_nonempty ω) :=
  Finset.le_max' _ 0 (zero_mem_visitedX ω)
end ClosedWalk
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n : ℕ} (ω : Word n) :
    (visitedX ω).card = spanX ω + 1 := by
  rw [visitedX_eq_Icc, Int.card_Icc]
  simp only [spanX]
  have hle : (visitedX ω).min' (visitedX_nonempty ω) ≤
      (visitedX ω).max' (visitedX_nonempty ω) :=
    (min_visitedX_nonpos ω).trans (max_visitedX_nonneg ω)
  omega
end SquareMaximality.ClosedWalk
