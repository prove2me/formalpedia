-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.hPart_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:29:44.5528+00:00
-- url     : https://prove2.me/submissions/2e235821-2cd4-40ae-85ad-cad9a000dc08

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution {h n : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hh : block k r h) (hn : col k r n) :
    hPart (k := k) (r := r) (h * n) = h := by
  funext i j
  unfold hPart
  split_ifs with h1 h2
  · rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [hn j j h1.2.2 (Or.inl le_rfl), if_pos rfl, mul_one]
    · intro l _ hl
      by_cases hlW : r ≤ l.val
      · rw [hn l j h1.2.2 (Or.inr hlW), if_neg hl, mul_zero]
      · rw [hh.1 i l (Or.inl (by omega)), if_neg, zero_mul]
        intro e; rw [e] at h1; omega
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · subst h2
    by_cases hi : i.val < r ∨ r + k < i.val
    · rw [hh.1 i i hi, if_pos rfl]
    · exfalso; apply h1; omega
  · by_cases hi : i.val < r ∨ r + k < i.val
    · rw [hh.2 i j hi, if_neg h2]
    · have hj : j.val < r ∨ r + k < j.val := by
        by_contra hj; apply h1; omega
      rw [hh.1 i j hj, if_neg h2]
end Formalism.MainNotions.BridgeCSB
