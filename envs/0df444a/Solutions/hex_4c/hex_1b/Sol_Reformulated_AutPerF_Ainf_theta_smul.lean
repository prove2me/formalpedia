-- Prove2me | solution 1 for Reformulated.AutPerF.Ainf.theta_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:59:18.423902+00:00
-- url     : https://prove2.me/submissions/d5f0274a-3406-43ff-8f8a-cd62b27f3a38

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Theorems.hex_e6.hex_22.Thm_Reformulated_AutPerF_AinfInv_theta_map
import Theorems.hex_ec.hex_5f.Thm_Reformulated_AutPerF_Ainf_theta_map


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
namespace Ainf
theorem _root_.solution (g : G) (x : Ainf p R) : Ainf.theta p R (g • x) = g • Ainf.theta p R x :=
  Ainf.theta_map _ x
end Ainf
end Reformulated.AutPerF
