-- Prove2me | solution 1 for GlobalTheory.SymResCount.freePos_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:00:41.439168+00:00
-- url     : https://prove2.me/submissions/5d6ed2f2-4f06-4629-aa81-540e571a4326

import Mathlib
import Definitions.hex_96.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPatOne
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_f5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateSymmetricUnipotentPattern

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SymResCount
open Formalism.L2.DIV
namespace GlobalTheory.SymResCount
theorem _root_.solution (ρ κ i j : ℕ) :
    GlobalTheory.SymRes.FreePos ρ κ i j ↔ (permFn ρ κ i < permFn ρ κ j ∧
      ¬ (ρ ≤ permFn ρ κ i ∧ permFn ρ κ i < ρ + κ ∧ permFn ρ κ j = ρ + κ)) := by
  unfold GlobalTheory.SymRes.FreePos permFn; split_ifs <;> omega
end GlobalTheory.SymResCount
