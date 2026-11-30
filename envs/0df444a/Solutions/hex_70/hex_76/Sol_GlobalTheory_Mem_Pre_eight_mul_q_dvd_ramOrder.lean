-- Prove2me | solution 1 for GlobalTheory.Mem.Pre.eight_mul_q_dvd_ramOrder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:45:36.488088+00:00
-- url     : https://prove2.me/submissions/9d602210-b5ac-4044-bb19-2d4cb230be85

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
attribute [instance] Pre.wordFin
open GlobalTheory.Mem.Pre
variable (B : Pre)
namespace GlobalTheory.Mem.Pre
theorem _root_.solution : 8 * B.host.q ∣ B.ramOrder :=
  Nat.mul_dvd_mul (Dvd.intro _ rfl) dvd_rfl
end GlobalTheory.Mem.Pre
