-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_3_3_4_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:34:38.007353+00:00
-- url     : https://prove2.me/submissions/cc4e970e-98ba-45df-98d7-8a0808e08035

import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_ef.hex_b7.Def_RNotes_P2M_PartII_entry_3_3_4_a_aux
import Definitions.hex_da.hex_71.Def_RNotes_PartII_Chapter03_Entry_3_3_4
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_3_3_4_a`

Title: Cubic theta quotient as Lambert difference.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.3.4, p. 57, eq. (3.3.7).
Follows from: `RNotes.PartII.Chapter03.Entry_3_3_4.product_eq_lambertSeries`. rnote proves the infinite product equals the difference of two Lambert series for norm q < 1.
Difference: Summability of the Lambert terms is not exported here; use positiveTerm_summable with positiveTerm_specialization, and treat q = 0 directly.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((q ^ (n)) / ((1 : ℂ) - (q ^ (3*n+1))))) ∧
    Summable (fun n : ℕ => ((q ^ (2*n+1)) / ((1 : ℂ) - (q ^ (3*n+2))))) ∧
    ((∑' n : ℕ, ((q ^ (n)) / ((1 : ℂ) - (q ^ (3*n+1))))) - (∑' n : ℕ, ((q ^ (2*n+1)) / ((1 : ℂ) - (q ^ (3*n+2)))))) =
      (((qPochInf (q ^ (3)) (q ^ (3))) ^ (3)) / (qPochInf q q)) := by
  exact ⟨first_lambert_summable_334 q hq, second_lambert_summable_334 q hq,
    lambert_identity_334 q hq⟩
