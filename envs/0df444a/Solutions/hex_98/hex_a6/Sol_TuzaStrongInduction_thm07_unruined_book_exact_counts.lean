-- Prove2me | solution 1 for TuzaStrongInduction.thm07_unruined_book_exact_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T16:30:14.059992+00:00
-- url     : https://prove2.me/submissions/32e5ea72-6eba-4d24-95cc-3b4d157888d5

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction in
theorem solution :
    countBool3 unruinedSpineAdded = 3 ∧
    countBool3 unruinedOppAdded = 3 ∧
    countBool3 unruinedSpineAdded + countBool3 unruinedOppAdded = 6 := by
  decide
