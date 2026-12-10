-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_10_2_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T19:23:03.517361+00:00
-- url     : https://prove2.me/submissions/5eb904bb-7e28-4bfe-992d-fa0dbdc8de7a

import Definitions.hex_83.hex_d5.Def_RNotes_P2M_PartI_theorem_10_2_1_aux
import Definitions.hex_28.hex_66.Def_RamanujanLostNotebook_PartI_ch10_ch10Gaussian
import Definitions.hex_90.hex_3f.Def_RamanujanLostNotebook_PartI_ch10_ch10U
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_10_2_1_b`

Title: Finite Bailey transformation at a=q.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Theorem 10.2.1, p. 243, eq. (10.2.11).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (M : ℕ) (alpha beta : ℕ → ℂ)
    (hq : ∀ k : ℕ, 0 < k → q ^ k ≠ 1)
    (hpair : ∀ n : ℕ, beta n =
      ∑ r ∈ Finset.range (n + 1),
        alpha r / (qPoch q q (n - r) * qPoch (q ^ 2) q (n + r))) :
    (∑ n ∈ Finset.range (M + 1), q ^ (n ^ 2 + n) * beta n) =
      (1 - q) / qPoch q q (2 * M + 1) *
        ∑ r ∈ Finset.range (M + 1), q ^ (r ^ 2 + r) * alpha r * ch10U q r M := by
  have hH : ch10Hyp q (2*M+1) := ch10Hyp_of_powers q (2*M+1) (fun k hk _ => hq k hk)
  have hpair' : ∀ n ≤ M, beta n =
      ∑ r ∈ Finset.range (n + 1), alpha r / (ch10P q (n - r) * qPoch (q^2) q (n + r)) := by
    intro n hn
    simpa [ch10P] using hpair n
  have h := ch10_bailey_b_upTo q M alpha beta hH hpair'
  simpa [ch10P] using h
