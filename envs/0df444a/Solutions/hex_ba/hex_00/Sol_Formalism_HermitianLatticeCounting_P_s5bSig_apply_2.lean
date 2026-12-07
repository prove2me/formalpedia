-- Prove2me | solution 2 for Formalism.HermitianLatticeCounting.P.s5bSig_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:56:54.008749+00:00
-- url     : https://prove2.me/submissions/7fd8544f-0ae8-41b0-b097-ee277b20b060

import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_13.hex_d8.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_SumComplexEmbeddingsEqSumInfinitePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Matrix Formalism.HermitianLatticeCounting.LatticeSumBounds
open scoped BigOperators ComplexConjugate
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P
open NumberField
open NumberField
variable {E : Type} [Field E] [NumberField E]
theorem solution (a : E) (w : InfinitePlace E) : complexEmbeddingVector a w = w.embedding a := by 
  rfl
