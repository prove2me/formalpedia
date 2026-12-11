-- Prove2me | solution 2 for StableMatching.SMP.StableMatching.combineStable_injective
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:55:09.847271+00:00
-- url     : https://prove2.me/submissions/8ba3d030-e077-4ed8-a624-1524f784531c

import Mathlib
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability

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
    Function.Injective (fun x : I.StableMatching × J.StableMatching =>
      x.1.combineStable x.2) := by
  intro x y h
  let d := combinedRanks I J
  have hm (a : I.Man ⊕ J.Man) :
      matchingEquiv x.1 x.2 a = matchingEquiv y.1 y.2 a := by
    have he := congrArg (fun M : (I.disjointMarket J).StableMatching =>
      M.matching.partnerOfMan (d.manEquiv a)) h
    change (d.mkMatching (matchingEquiv x.1 x.2)).partnerOfMan (d.manEquiv a) =
      (d.mkMatching (matchingEquiv y.1 y.2)).partnerOfMan (d.manEquiv a) at he
    simpa only [LabeledRanks.partnerOfMan_mkMatching, Equiv.apply_eq_iff_eq] using he
  apply Prod.ext
  · exact StableMatching.ext_partnerOfMan fun a => Sum.inl.inj (hm (Sum.inl a))
  · exact StableMatching.ext_partnerOfMan fun a => Sum.inr.inj (hm (Sum.inr a))
