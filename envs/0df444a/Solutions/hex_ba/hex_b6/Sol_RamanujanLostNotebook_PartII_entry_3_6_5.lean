-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_6_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:59:16.873128+00:00
-- url     : https://prove2.me/submissions/ac3433f8-d1cb-4d13-96fe-d6dff3429258

import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_72.hex_0a.Def_RNotes_P2M_PartII_entry_3_6_5_aux
import Definitions.hex_37.hex_eb.Def_RNotes_PartII_Chapter03_Entry_3_6_5
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_6_5`

Title: Corrected finite-residue theta identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.6.5, p. 78, eq. (3.6.8).
Follows from: `RNotes.PartII.Chapter03.Entry_3_6_5.correctedIdentity`. rnote proves the doubled identity 2 * (residue sum) = phi(-q)^2 * phi(-(q^k)) for all k > 0 on the disk. The theorem correctedIdentity states it for the continued form; correctedStatement_iff_literalCorrectedStatement (q != 0) converts it to the node's literal form. Also checked numerically at q = 0.3+0.1i for k = 1, 2, 3.
Difference: The node states the literal-sum form; getting it from rnote needs correctedStatement_iff_literalCorrectedStatement, which also needs q != 0 (the node has it).
Difference: rnote indexes the residue by Fin (2k) while the node uses Finset.range (2k) with a natural-number cast; these sums agree by Fin.sum_univ_eq_sum_range.
Difference: Lambert exponent: rnote's thetaForwardInteger r - k*n^2 - j*n equals the node's (r*(r+1))/2 - k z^2 - j z with r = 2kz+j.
Difference: The printed source equation lacks the factor 2; rnote refutes the printed form (printedStatement_false). The node already contains the factor 2.
Difference: Summability is exported: thetaTerm_summable and lambertTerm_summable, both needing q != 0 and k > 0.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (k : ℕ) (hk : 0 < k) :
    (∀ j ∈ Finset.range (2 * k), Summable (fun z : ℤ => (q ^ ((k : ℤ)*z^2+(j : ℤ)*z))) ∧ Summable (fun z : ℤ => ((q ^ (((2*(k : ℤ)*z+(j : ℤ))*(2*(k : ℤ)*z+(j : ℤ)+1))/2-(k : ℤ)*z^2-(j : ℤ)*z)) / ((1 : ℂ) + (q ^ (2*(k : ℤ)*z+(j : ℤ))))))) ∧
    ((2 : ℂ) * (∑ j ∈ Finset.range (2 * k), ((((-1 : ℂ) ^ (j)) * (∑' z : ℤ, (q ^ ((k : ℤ)*z^2+(j : ℤ)*z)))) * (∑' z : ℤ, ((q ^ (((2*(k : ℤ)*z+(j : ℤ))*(2*(k : ℤ)*z+(j : ℤ)+1))/2-(k : ℤ)*z^2-(j : ℤ)*z)) / ((1 : ℂ) + (q ^ (2*(k : ℤ)*z+(j : ℤ))))))))) =
      (((thetaPhi (-q)) ^ (2)) * (thetaPhi (-(q ^ (k))))) := by
  exact ⟨summable_365 q hq hq0 k hk, identity_365 q hq hq0 k hk⟩
