-- Prove2me | solution 1 for GlobalTheory.FinGL.RootExchange.mem_unip_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:47:03.652305+00:00
-- url     : https://prove2.me/submissions/df41553f-0745-4c1f-bd13-416d4c0e54d8

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_91.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicitySuccEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.RootExchange
open Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}
namespace GlobalTheory.FinGL.RootExchange
theorem _root_.solution (g : GL (Fin r) F) : g ∈ unip F r ↔
    (∀ i, (g : Matrix (Fin r) (Fin r) F) i i = 1) ∧
      ∀ i j : Fin r, j.val < i.val → (g : Matrix (Fin r) (Fin r) F) i j = 0 :=
  ⟨fun h => ⟨h.2, fun _ _ e => h.1 e⟩, fun h => ⟨fun i j e => h.2 i j e, h.1⟩⟩
end GlobalTheory.FinGL.RootExchange
