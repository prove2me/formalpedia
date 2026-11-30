-- Prove2me | solution 1 for PI.LocHerm.SlopeTestRemainingChoices.nm_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:47:45.197292+00:00
-- url     : https://prove2.me/submissions/87a42b82-7d59-4a02-86d4-9c6437b2adfe

import Definitions.hex_e4.hex_bc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LinQRawRange
import Definitions.hex_99.hex_a8.Def_Formalism_PeriodIntegrals_AlgebraMapMemO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel MeasureTheory
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.SlopeTestRemainingChoices
open Polynomial Topology
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable (L : LocE F E)
namespace PI.LocHerm.SlopeTestRemainingChoices
theorem _root_.solution (x : E) : ∃ a : F, algebraMap F E a = x * L.cj x :=
  (L.cj_fix _).1 (by rw [map_mul, L.cj_cj, mul_comm])
end PI.LocHerm.SlopeTestRemainingChoices
