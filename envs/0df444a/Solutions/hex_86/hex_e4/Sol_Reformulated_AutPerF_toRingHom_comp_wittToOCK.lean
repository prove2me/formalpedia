-- Prove2me | solution 1 for Reformulated.AutPerF.toRingHom_comp_wittToOCK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:02.294358+00:00
-- url     : https://prove2.me/submissions/3558e416-cae5-4e2a-b5f6-21416fc7810c

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f0.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Residue
import Definitions.hex_b8.hex_8b.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Coefficients
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Theorems.hex_3c.hex_25.Thm_Reformulated_AutPerF_smul_wittToOCK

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
theorem _root_.solution (g : GalK K) :
    (MulSemiringAction.toRingHom (GalK K) (OCK K) g).comp (wittToOCK p K) = wittToOCK p K :=
  RingHom.ext (smul_wittToOCK p K g)
end Reformulated.AutPerF
