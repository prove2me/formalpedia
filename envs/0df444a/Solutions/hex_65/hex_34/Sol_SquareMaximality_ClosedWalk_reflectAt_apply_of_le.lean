-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.reflectAt_apply_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:22:17.363377+00:00
-- url     : https://prove2.me/submissions/11354d37-caf5-49cf-b14b-7f58b617ca80

import Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply


attribute [local simp] SquareMaximality.ClosedWalk.signValue_not
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_lt

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n σ : ℕ} (γ : OneWord n) (i : Fin n)
    (hi : σ ≤ i.1) : reflectAt σ γ i = !γ i := by
  simp [reflectAt, show ¬ i.1 < σ by omega]
end SquareMaximality.ClosedWalk
