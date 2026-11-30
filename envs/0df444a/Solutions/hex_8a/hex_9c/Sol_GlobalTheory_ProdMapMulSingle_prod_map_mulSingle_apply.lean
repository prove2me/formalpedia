-- Prove2me | solution 1 for GlobalTheory.ProdMapMulSingle.prod_map_mulSingle_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:21:29.872713+00:00
-- url     : https://prove2.me/submissions/8e985936-b03a-45d1-a72f-66705d25f270

import Mathlib
import Definitions.hex_6e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdMapMulSingleApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1 u_2
open GlobalTheory GlobalTheory.ProdMapMulSingle
namespace GlobalTheory.ProdMapMulSingle
theorem _root_.solution {ι : Type u_1} [DecidableEq ι] {M : ι → Type u_2}
    [(i : ι) → Monoid (M i)] (x : (i : ι) → M i) (l : List ι) (hl : List.Nodup l) (w : ι) :
    List.prod (List.map (fun (i : ι) ↦ Pi.mulSingle i (x i)) l) w
      = if w ∈ l then x w else (1 : M w) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih hl']
    by_cases h : w = a
    · subst h
      rw [if_neg ha, if_pos List.mem_cons_self, Pi.mulSingle_eq_same, mul_one]
    · rw [Pi.mulSingle_eq_of_ne h, one_mul]
      simp only [List.mem_cons, h, false_or]
end GlobalTheory.ProdMapMulSingle
