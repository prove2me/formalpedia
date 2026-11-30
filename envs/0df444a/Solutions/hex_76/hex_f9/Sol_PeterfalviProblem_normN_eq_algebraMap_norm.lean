-- Prove2me | solution 1 for PeterfalviProblem.normN_eq_algebraMap_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:45:34.609331+00:00
-- url     : https://prove2.me/submissions/165d1b2b-5347-4799-bce1-8215a807142d

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
import Definitions.hex_30.hex_6e.Def_PeterfalviProblem_Statement
import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits

set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ)
namespace PeterfalviProblem
theorem _root_.solution [Fact p.Prime] (hq : q ≠ 0) (x : GaloisField p q) :
    normN p q x = algebraMap (ZMod p) (GaloisField p q) (Algebra.norm (ZMod p) x) := by
  simpa [normN, GaloisField.finrank p hq, Nat.card_zmod]
    using (FiniteField.algebraMap_norm_eq_prod_pow (ZMod p) (GaloisField p q) x).symm
end PeterfalviProblem
