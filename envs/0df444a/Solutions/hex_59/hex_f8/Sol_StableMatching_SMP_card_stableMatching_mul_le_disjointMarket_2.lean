-- Prove2me | solution 2 for StableMatching.SMP.card_stableMatching_mul_le_disjointMarket
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:56:23.990629+00:00
-- url     : https://prove2.me/submissions/9fc4fd33-baee-42d3-8d0d-38557043161c

import Mathlib
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Theorems.hex_b8.hex_e9.Thm_StableMatching_SMP_StableMatching_combineStable_injective

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

variable {k l : ℕ}

end SMP

end StableMatching

variable {n : ℕ} {smp : StableMatching.SMP n}



open StableMatching

open StableMatching.SMP

variable {k l : ℕ}


theorem solution (I : SMP k) (J : SMP l) :
    Fintype.card I.StableMatching * Fintype.card J.StableMatching ≤
      Fintype.card (I.disjointMarket J).StableMatching := by
  rw [← Fintype.card_prod]
  exact Fintype.card_le_of_injective _ (StableMatching.combineStable_injective I J)
