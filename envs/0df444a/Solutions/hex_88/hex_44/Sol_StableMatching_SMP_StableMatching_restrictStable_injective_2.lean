-- Prove2me | solution 2 for StableMatching.SMP.StableMatching.restrictStable_injective
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:55:44.132696+00:00
-- url     : https://prove2.me/submissions/a0910fe6-1eb2-4616-966f-0e33543505dd

import Mathlib
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_eb.hex_d8.Def_StableMatching_Basic_Submarket

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace StableMatching

variable {n : ℕ}

variable {smp : SMP n}

end StableMatching

end SMP

end StableMatching

variable {n : ℕ} {smp : StableMatching.SMP n}



open StableMatching

open StableMatching.SMP

open StableMatching.SMP.StableMatching

variable {n : ℕ}

variable {smp : SMP n}


theorem solution (μ : smp.StableMatching) (Y : Finset smp.Man) :
    Function.Injective (μ.restrictStable Y) := by
  intro N P he
  apply Subtype.ext
  apply StableMatching.ext_partnerOfMan
  intro a
  by_cases ha : a ∈ Y
  · let m : ↥Y := ⟨a, ha⟩
    let d := submarketRanks μ Y
    have h := congrArg (fun S : (μ.submarket Y).StableMatching =>
      S.matching.partnerOfMan (d.manEquiv m)) he
    change (d.mkMatching (restrictedEquiv μ Y N)).partnerOfMan (d.manEquiv m) =
      (d.mkMatching (restrictedEquiv μ Y P)).partnerOfMan (d.manEquiv m) at h
    simp only [LabeledRanks.partnerOfMan_mkMatching, Equiv.apply_eq_iff_eq] at h
    change N.val.matching.partnerOfMan m.val = P.val.matching.partnerOfMan m.val
    rw [← submarket_partner μ N, ← submarket_partner μ P, h]
  · exact (N.property ha).trans (P.property ha).symm
