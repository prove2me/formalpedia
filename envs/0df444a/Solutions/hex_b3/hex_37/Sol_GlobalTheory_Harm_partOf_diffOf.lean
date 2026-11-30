-- Prove2me | solution 1 for GlobalTheory.Harm.partOf_diffOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:13:53.238799+00:00
-- url     : https://prove2.me/submissions/805d245c-0661-4924-89fc-047e85f562c2

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Theorems.hex_35.hex_cd.Thm_GlobalTheory_Harm_partOf_eq_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
namespace GlobalTheory.Harm
theorem _root_.solution {m : ℕ} {l : Fin m → ℕ} (hl : Antitone l) : partOf (diffOf l) = l := by
  funext i
  obtain ⟨i, hi⟩ := i
  induction' hd : m - i with d ih generalizing i
  · omega
  · rw [partOf_eq_add, diffOf]
    split_ifs with h
    · rw [ih (i + 1) h (by omega)]
      exact Nat.sub_add_cancel (hl (by simp [Fin.le_def]))
    · simp
end GlobalTheory.Harm
