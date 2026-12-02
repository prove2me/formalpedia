-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.firstHitX_reflectXAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:36:07.054172+00:00
-- url     : https://prove2.me/submissions/5632ee33-d694-44c7-baa6-8ab58dd9a9c3

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
import Theorems.hex_53.hex_22.Thm_SquareMaximality_ClosedWalk_firstHitX_le_length
import Theorems.hex_ad.hex_e3.Thm_SquareMaximality_ClosedWalk_position_firstHitX
import Theorems.hex_45.hex_89.Thm_SquareMaximality_ClosedWalk_firstHitX_strict_minimal
import Theorems.hex_77.hex_c0.Thm_SquareMaximality_ClosedWalk_firstHitX_eq_of_hit_of_minimal
import Theorems.hex_09.hex_32.Thm_SquareMaximality_ClosedWalk_position_reflectXAt_of_le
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



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n : ℕ} (ω : Word n) (k : ℤ) (hk : k ∈ visitedX ω) :
    let σ := firstHitX ω k hk
    let ω' := reflectXAt σ ω
    ∀ hk' : k ∈ visitedX ω', firstHitX ω' k hk' = σ := by
  dsimp only
  intro hk'
  apply firstHitX_eq_of_hit_of_minimal
  · exact firstHitX_le_length ω k hk
  · rw [position_reflectXAt_of_le ω le_rfl, position_firstHitX]
  · intro t ht hpos
    rw [position_reflectXAt_of_le ω (Nat.le_of_lt ht)] at hpos
    exact firstHitX_strict_minimal ω k hk ht hpos
end SquareMaximality.ClosedWalk
