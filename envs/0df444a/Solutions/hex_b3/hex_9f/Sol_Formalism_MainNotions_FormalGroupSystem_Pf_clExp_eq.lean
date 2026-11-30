-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.clExp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:28:29.521727+00:00
-- url     : https://prove2.me/submissions/a3a6b94c-39d2-411b-9d2d-a35e2520a2b7

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (j l : ℕ) (hl : l ≤ r) :
    clExp t r lam0 w j l =
      ∑ s ∈ univ.filter (fun s : Fin n' => ¬ IsOddPos s),
        (∑ i ∈ Icc 1 r, lamI lam0 s i - ∑ i ∈ Icc 1 (r - l), lamI lam0 s i + (l : ℤ) * w 1 s) +
      ((n' / 2 : ℕ) : ℤ) * l * ((NN k1 t j : ℤ) - 2 * r + l - t) := by
  unfold clExp muZ Nprime
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast [Nat.cast_sub hl]
  ring
end Formalism.MainNotions.FormalGroupSystem.Pf
