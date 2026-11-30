-- Prove2me | solution 1 for Bl.general_b_fact_upper_form.goal1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:40:59.055826+00:00
-- url     : https://prove2.me/submissions/426dfd44-eef5-49aa-b50a-25a6b09ba592

import Mathlib
import Definitions.hex_ee.hex_85.Def_Lemmata_GeneralBFactUpperForm_Imports

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_3 u_4
open Bl Bl.general_b_fact_upper_form
namespace Bl.general_b_fact_upper_form
theorem _root_.solution :
  ∀ {LL : Type u_3} {M : Type u_4} [inst : Field.{u_3} LL] [inst_1 : AddCommGroup.{u_4} M]
  [inst_2 : Module.{u_3, u_4} LL M] (T : Module.End.{u_3, u_4} LL M) (W : Submodule.{u_3, u_4} LL M),
  (∀ (x : M),
      Membership.mem.{u_4, u_4} W x → Membership.mem.{u_4, u_4} W (DFunLike.coe.{u_4 + 1, u_4 + 1, u_4 + 1} T x)) →
    ∀ (p : Polynomial.{u_3} LL) (x : M),
      Membership.mem.{u_4, u_4} W x →
        Membership.mem.{u_4, u_4} W
          (DFunLike.coe.{u_4 + 1, u_4 + 1, u_4 + 1}
            (DFunLike.coe.{max (u_4 + 1) (u_3 + 1), u_3 + 1, u_4 + 1} (Polynomial.aeval.{u_3, u_4} T) p) x) := by
  intro LL M _ _ _ T W hW p
  refine Polynomial.induction_on p ?_ ?_ ?_
  · intro a x hx
    rw [Polynomial.aeval_C, Module.algebraMap_end_apply]
    exact W.smul_mem a hx
  · intro p q hp hq x hx
    rw [map_add, LinearMap.add_apply]
    exact W.add_mem (hp x hx) (hq x hx)
  · intro n a h x hx
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, Module.End.mul_apply]
    exact h (T x) (hW x hx)
end Bl.general_b_fact_upper_form
