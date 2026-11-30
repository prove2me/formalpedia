-- Prove2me | solution 1 for PeterfalviProblem.FrobFam.false_of_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:27:57.157368+00:00
-- url     : https://prove2.me/submissions/95a0802b-579f-4843-b483-c566cfbe2919

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Theorems.hex_ec.hex_23.Thm_PeterfalviProblem_false_of_skewPair_self_frobenius_family

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.FrobFam
variable {data : Witness p q G} {e : ℕ}
namespace PeterfalviProblem.FrobFam
theorem _root_.solution (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hq3 : q ≠ 3) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {A X Y : GaloisField p q} (hA0 : A ≠ 0) (hXY : ¬(X = 0 ∧ Y = 0))
    (h : FrobFam data e A A X Y) : False :=
  false_of_skewPair_self_frobenius_family data hp hqprime hq3 hqodd he hcube hexp hA0 hXY h
end PeterfalviProblem.FrobFam
