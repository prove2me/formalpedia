-- Prove2me | solution 1 for BoundInfo.theorem_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:40:30.744091+00:00
-- url     : https://prove2.me/submissions/8e2a325a-9cea-44c8-8fee-b95334504af8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_bb.hex_53.Def_BoundInfo_PauwelsSecretKeyRate
import Definitions.hex_f5.hex_a1.Def_BoundInfo_PauwelsFormationCost
import Definitions.hex_8b.hex_bf.Def_BoundInfo_Horodecki
import Theorems.hex_25.hex_47.Thm_BoundInfo_theorem_I_2
import Theorems.hex_0c.hex_61.Thm_BoundInfo_eq_I_4

set_option autoImplicit false

open Classical

open BoundInfo
/-- Theorem 2, arXiv:2607.25838v2, p. 4: the family of Table II satisfies `S(X;Y‖Z) > 0` for
every `3 < α ≤ 5`, whereas `I_form(X;Y|Z) = 0` for `2 ≤ α ≤ 3`. -/
theorem solution :
    (∀ α : ℝ, 3 < α → α ≤ 5 → 0 < secretKeyRate (horSource α)) ∧
    (∀ α : ℝ, 2 ≤ α → α ≤ 3 → formationCost (horSource α) = 0) :=
  ⟨fun α h₃ h₅ => (theorem_I_2 α h₃ h₅).2,
    fun α h₂ h₃ => (eq_I_4 α h₂ h₃).2.2.2.1⟩
