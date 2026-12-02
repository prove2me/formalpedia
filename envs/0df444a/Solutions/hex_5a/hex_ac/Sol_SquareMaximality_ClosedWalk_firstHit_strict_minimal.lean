-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.firstHit_strict_minimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:26:23.599188+00:00
-- url     : https://prove2.me/submissions/88f01580-a92f-4b68-b6ca-0609e1fd8812

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
import Theorems.hex_ee.hex_cf.Thm_SquareMaximality_ClosedWalk_firstHit_le_length
import Theorems.hex_f2.hex_cb.Thm_SquareMaximality_ClosedWalk_firstHit_minimal

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n : ℕ} (γ : OneWord n) (k : ℤ)
    (hk : k ∈ oneVisited γ) {t : ℕ} (ht : t < firstHit γ k hk) :
    onePosition γ t ≠ k := by
  intro hpos
  exact (Nat.not_le_of_lt ht) (firstHit_minimal γ k hk
    (le_trans (Nat.le_of_lt ht) (firstHit_le_length γ k hk)) hpos)
end SquareMaximality.ClosedWalk
