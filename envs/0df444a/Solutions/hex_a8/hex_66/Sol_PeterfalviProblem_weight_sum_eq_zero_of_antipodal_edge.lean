-- Prove2me | solution 1 for PeterfalviProblem.weight_sum_eq_zero_of_antipodal_edge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:51:01.242956+00:00
-- url     : https://prove2.me/submissions/21c48470-8fdd-4809-8f6d-4311ce528bdf

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Theorems.hex_69.hex_f0.Thm_PeterfalviProblem_false_of_antipodal_edge

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hq3 : q ≠ 3) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {p₀ p₁ r₀ r₁ : normOneUnits p q}
    (hpp : normOneVal p₀ = normOneVal p₁ + 1) (hrr : normOneVal r₀ = normOneVal r₁ + 1)
    (hne : normOneVal p₀ ≠ normOneVal r₀)
    (hopp : normOneVal r₁ ^ e - normOneVal p₁ ^ e
      = -(normOneVal r₀ ^ e - normOneVal p₀ ^ e)) :
    (normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e))
      + (normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e)) = 0 := by
  by_contra hK
  exact false_of_antipodal_edge data hp hqprime hq3 hqodd he hcube hexp hpp hrr hne hopp hK
end PeterfalviProblem
