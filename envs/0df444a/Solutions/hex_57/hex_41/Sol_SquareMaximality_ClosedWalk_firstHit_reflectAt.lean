-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.firstHit_reflectAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:27:30.786357+00:00
-- url     : https://prove2.me/submissions/b4e686d6-36ca-40b7-952d-97b8f71dea33

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
import Theorems.hex_ee.hex_cf.Thm_SquareMaximality_ClosedWalk_firstHit_le_length
import Theorems.hex_16.hex_f6.Thm_SquareMaximality_ClosedWalk_onePosition_firstHit
import Theorems.hex_0f.hex_9d.Thm_SquareMaximality_ClosedWalk_firstHit_eq_of_hit_of_minimal
import Theorems.hex_5a.hex_ac.Thm_SquareMaximality_ClosedWalk_firstHit_strict_minimal
import Theorems.hex_15.hex_e0.Thm_SquareMaximality_ClosedWalk_onePosition_reflectAt_of_le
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
theorem _root_.solution {n : ℕ} (γ : OneWord n) (k : ℤ)
    (hk : k ∈ oneVisited γ) :
    let σ := firstHit γ k hk
    let γ' := reflectAt σ γ
    ∀ hk' : k ∈ oneVisited γ', firstHit γ' k hk' = σ := by
  dsimp only
  intro hk'
  apply firstHit_eq_of_hit_of_minimal
  · exact firstHit_le_length γ k hk
  · rw [onePosition_reflectAt_of_le γ le_rfl, onePosition_firstHit]
  · intro t ht hpos
    rw [onePosition_reflectAt_of_le γ (Nat.le_of_lt ht)] at hpos
    exact firstHit_strict_minimal γ k hk ht hpos
end SquareMaximality.ClosedWalk
