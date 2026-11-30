-- Prove2me | solution 1 for PeterfalviProblem.SkewPair.conjPair_of_self_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:49:59.17232+00:00
-- url     : https://prove2.me/submissions/a0bad0ab-a658-4092-9af4-62c829271b02

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Theorems.hex_45.hex_ee.Thm_PeterfalviProblem_SkewPair_self_symm
import Theorems.hex_ec.hex_20.Thm_PeterfalviProblem_SkewPair_conjPair_of_self

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.SkewPair
variable {data : Witness p q G} {e : ℕ}
namespace PeterfalviProblem.SkewPair
theorem _root_.solution {A X Y : GaloisField p q} (h : SkewPair data e A A X Y)
    (hA : IsSquare (-A)) (hA0 : A ≠ 0) :
    ConjPair data e (Y * ((-A) ^ e)⁻¹) (X * ((-A) ^ e)⁻¹) :=
  conjPair_of_self h.self_symm hA (neg_ne_zero.mpr hA0)
end PeterfalviProblem.SkewPair
