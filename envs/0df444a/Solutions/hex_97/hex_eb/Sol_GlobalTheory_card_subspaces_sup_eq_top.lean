-- Prove2me | solution 1 for GlobalTheory.card_subspaces_sup_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:59:09.496164+00:00
-- url     : https://prove2.me/submissions/83dce769-c942-4b92-8142-2377721efddb

import Mathlib
import Definitions.hex_5b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetModNeZeroIff
import Definitions.hex_ff.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardSubspacesSupEqTop
import Theorems.hex_a9.hex_41.Thm_GlobalTheory_AdaptedLocalData_card_sup_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (k : Type) [Field k] [Finite k] (r t : ℕ) (R : Submodule k (Fin (r + t) → k)),
      Module.finrank k R ≤ r →
      Nat.card {U : Submodule k (Fin (r + t) → k) // Module.finrank k U = t ∧ R ⊔ U = ⊤} =
        if Module.finrank k R = r then Nat.card k ^ (r * t) else 0 := by
  intro k _ _ r t R hR
  convert AdaptedLocalData.card_sup_eq_top r t R hR
end GlobalTheory
