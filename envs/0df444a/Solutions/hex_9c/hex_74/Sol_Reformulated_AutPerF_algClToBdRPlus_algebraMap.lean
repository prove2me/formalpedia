-- Prove2me | solution 1 for Reformulated.AutPerF.algClToBdRPlus_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:43:38.274842+00:00
-- url     : https://prove2.me/submissions/744c4961-c524-4bc8-9964-92a9e518da5d

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f0.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Residue
import Definitions.hex_b8.hex_8b.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Coefficients
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Theorems.hex_c8.hex_45.Thm_Reformulated_AutPerF_BdRPlus_wittSection_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u
variable (p : ℕ) [Fact p.Prime]
variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [Fact (‖(p : K)‖ < 1)]
  [IsDiscreteValuationRing (unitBall K)] [CharP (ResK K) p] [PerfectRing (ResK K) p]
namespace Reformulated.AutPerF
theorem _root_.solution (a : KZero p K) :
    algClToBdRPlus p K (algebraMap _ _ a) =
      algebraMap _ _ (AinfInv.liftFracWitt p (wittToOCK p K) a) :=
  BdRPlus.wittSection_algebraMap _ _ _ a
end Reformulated.AutPerF
