-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.wedge_wedge_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:03.850326+00:00
-- url     : https://prove2.me/submissions/59cde7ca-7a46-4fd3-a79a-37ab398eee84

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeOfLt
import Theorems.hex_09.hex_59.Thm_GlobalTheory_TorsionForm_Pullback_sgn_erase_of_lt
import Theorems.hex_57.hex_12.Thm_GlobalTheory_TorsionForm_Pullback_sgn_erase_of_gt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution {m : ℕ} {i k : Fin m} (hik : i < k) (w : Ext m) :
    wedge i (wedge k w) = -wedge k (wedge i w) := by
  funext S
  have hne : i ≠ k := hik.ne
  simp only [wedge, Pi.neg_apply, Finset.mem_erase]
  by_cases hi : i ∈ S <;> by_cases hk : k ∈ S <;> simp [hi, hk, hne, hne.symm]
  rw [sgn_erase_of_lt hik, sgn_erase_of_gt hik hi, Finset.erase_right_comm]
  ring
end GlobalTheory.TorsionForm.Pullback
