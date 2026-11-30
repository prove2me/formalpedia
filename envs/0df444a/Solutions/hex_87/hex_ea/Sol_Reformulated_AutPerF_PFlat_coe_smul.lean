-- Prove2me | solution 1 for Reformulated.AutPerF.PFlat.coe_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:04:08.917436+00:00
-- url     : https://prove2.me/submissions/c1a48efb-eda3-4d97-9028-0470d7901c6f

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action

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
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] {G : Type*} [Group G] [MulSemiringAction G R]
variable [Fact ¬IsUnit (p : R)]
variable [IsAdicComplete (span {(p : R)}) R]
namespace Reformulated.AutPerF
namespace PFlat
theorem _root_.solution (g : G) (ϖ : PFlat p R) : (g • ϖ).1 = g • ϖ.1 := rfl
end PFlat
end Reformulated.AutPerF
