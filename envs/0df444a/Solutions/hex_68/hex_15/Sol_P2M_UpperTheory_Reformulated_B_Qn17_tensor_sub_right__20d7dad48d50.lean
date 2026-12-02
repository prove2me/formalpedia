-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_Qn17_tensor_sub_right__20d7dad48d50
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:54.552422+00:00
-- url     : https://prove2.me/submissions/968a84ae-8164-4d82-b644-cc51968a9fe2

import Mathlib
import Definitions.hex_57.hex_cd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TensorSubRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Qn17.tensor_sub_right
theorem _root_.solution.{u} :
    ∀ {R : Type} [inst : CommRing R] (M N : Type u) [inst_1 : AddCommMonoid M]
    [inst_2 : AddCommMonoid N] [inst_3 : _root_.Module R M] [inst_4 : _root_.Module R N] [Subsingleton N],
    Subsingleton (TensorProduct R M N) := by
  intro R _ M N _ _ _ _ _
  have h : ∀ x : TensorProduct R M N, x = 0 := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul m n => rw [Subsingleton.elim n 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun x y => (h x).trans (h y).symm⟩
end UpperTheory.Reformulated.B.Qn17.tensor_sub_right
