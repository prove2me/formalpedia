-- Prove2me | solution 1 for Reformulated.AutPerF.Bcris.smul_toBdR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:31:52.169181+00:00
-- url     : https://prove2.me/submissions/064d9eca-366e-4d55-a041-db6aa42130a1

import Mathlib
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_a4.hex_84.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamLog
import Definitions.hex_66.hex_4a.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_CrisTheta
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Comparison
import Theorems.hex_e1.hex_2c.Thm_Reformulated_AutPerF_Bcris_map_toBdR
import Theorems.hex_43.hex_a2.Thm_Reformulated_AutPerF_Bst_map_toBdR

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
open scoped Nat
open Reformulated Reformulated.AutPerF
universe u v
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [IsDomain R] [ValuationRing R] [CharZero R] [IsAlgClosed (FractionRing R)]
variable {S : Type v} [CommRing S] [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]
  [IsDomain S] [ValuationRing S] [CharZero S] [IsAlgClosed (FractionRing S)]
variable {G : Type*} [Group G] [MulSemiringAction G R]
namespace Reformulated.AutPerF
namespace Bcris
theorem _root_.solution (g : G) (x : Bcris p R) :
    g • Bcris.toBdR p R x = Bcris.toBdR p R (g • x) :=
  Bcris.map_toBdR (MulSemiringAction.toRingEquiv G R g) _ x
end Bcris
end Reformulated.AutPerF
