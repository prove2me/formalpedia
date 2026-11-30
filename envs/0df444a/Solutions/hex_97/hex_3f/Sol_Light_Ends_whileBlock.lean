-- Prove2me | solution 1 for Light.Ends.whileBlock
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:04:12.749632+00:00
-- url     : https://prove2.me/submissions/17b2741a-2865-4142-b790-ac7d35d76cf0

import Definitions.hex_d2.hex_9b.Def_Submission_ThreeSumApsp_Lang_Logic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Definitions.hex_8a.hex_e0.Def_Submission_ThreeSumApsp_Lang_Rules
import Theorems.hex_a0.hex_07.Thm_Light_Ends_block
import Theorems.hex_49.hex_cb.Thm_Light_Ends_whileConst
set_option autoImplicit false
section
open Light
variable {lim : Limits} {P : Program} {d : ℕ}
namespace Light
namespace Ends
theorem _root_.solution {σ : State} {c : Cond} {body : Stmt} {T : ℕ} {Q : State → Prop} (I : ℕ → State → Prop) (n : ℕ)
    (start : I 0 σ)
    (round : ∀ (j : ℕ) (σ : State), j < n → I j σ → c.Safe lim σ ∧ c.Holds σ ∧ body.Runs lim σ (I (j + 1)))
    (done : ∀ σ : State, I n σ → c.Safe lim σ ∧ ¬c.Holds σ ∧ Q σ)
    (hT : n * (c.cost + 1 + body.blockCost) + (c.cost + 1) ≤ T := by
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [] <;>
            first
            | omega
            | (ring_nf; omega))) :
    Ends lim P d (.while c body) σ T Q :=
  Ends.whileConst I n body.blockCost start
    (fun j σ hj hI => ⟨(round j σ hj hI).1, (round j σ hj hI).2.1, Ends.block (round j σ hj hI).2.2 le_rfl⟩) done hT
end Ends
end Light
