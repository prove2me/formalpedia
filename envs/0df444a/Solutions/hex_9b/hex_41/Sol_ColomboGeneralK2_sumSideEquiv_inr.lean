-- Prove2me | solution 1 for ColomboGeneralK2.sumSideEquiv_inr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:24:41.419252+00:00
-- url     : https://prove2.me/submissions/5b7e79f0-2e2b-430e-a8bd-47d136a1c951

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle

set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
namespace ColomboGeneralK2
theorem _root_.solution (m : Nat) (q : Fin m) :
    sumSideEquiv m (Sum.inr q) = (q, 1) :=
  rfl
end ColomboGeneralK2
