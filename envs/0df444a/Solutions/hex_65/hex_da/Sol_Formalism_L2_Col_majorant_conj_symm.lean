-- Prove2me | solution 1 for Formalism.L2.Col.majorant_conj_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:16.232252+00:00
-- url     : https://prove2.me/submissions/7679729a-d961-42d4-9b39-290acacf5087

import Mathlib
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_5d.hex_6d.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_SpanMuMin
import Definitions.hex_8d.hex_81.Def_Formalism_LocalToGlobal_Columns_MaxSlopeOrthogonalNegLog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.L2.Col
theorem _root_.solution (A : HLat K) (v : InfinitePlace K) (x y : A.V) :
    majAt A.b A.X v y x = star (majAt A.b A.X v x y) := by
  unfold Formalism.HermitianLatticesTheory.majAt
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul', star_star, mul_comm]
end Formalism.L2.Col
