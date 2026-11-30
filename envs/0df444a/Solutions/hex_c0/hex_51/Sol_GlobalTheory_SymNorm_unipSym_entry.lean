-- Prove2me | solution 1 for GlobalTheory.SymNorm.unipSym_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:09:12.49889+00:00
-- url     : https://prove2.me/submissions/9ece786a-3370-4e84-ad59-45edc76faaba

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_0f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserUnipSymCharPattern

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.SymNorm
variable {k : Type} [Field k] {n : ℕ}
namespace GlobalTheory.SymNorm
theorem _root_.solution {ρ κ : ℕ} {g : GL (Fin n) k} (hg : g ∈ unipSym k n ρ κ) {i j : Fin n} (h : ¬ Prec ρ κ i j) :
    (g : Matrix (Fin n) (Fin n) k) i j = (1 : Matrix (Fin n) (Fin n) k) i j := by
  rcases lt_trichotomy i.val j.val with h1 | h1 | h1
  · have h3 : ρ ≤ i.val ∧ i.val < ρ + κ ∧ j.val = ρ + κ := by
      by_contra hc; exact h ⟨h1, hc⟩
    rw [hg.2 i j h3.1 h3.2.1 h3.2.2, one_apply_ne (fun e => by rw [e] at h1; omega)]
  · have := Fin.ext h1; subst this; rw [hg.1.2 i, one_apply_eq]
  · rw [hg.1.1 (show j.val < i.val from h1), one_apply_ne (fun e => by rw [e] at h1; omega)]
end GlobalTheory.SymNorm
