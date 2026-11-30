-- Prove2me | solution 1 for GlobalTheory.Mem.Pre.auxiliary_frame_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:24:35.215761+00:00
-- url     : https://prove2.me/submissions/009ae5a5-5018-405e-9e8f-eb076d024359

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Theorems.hex_1e.hex_c5.Thm_GlobalTheory_Mem_auxiliary_frame_zero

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
theorem _root_.solution : letI := B.host.cmStar; ∀ j, j < B.R.m → HasHyperbolicAuxiliaryFrame B.sp j := by
  letI := B.host.cmStar
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | h
  · exact auxiliary_frame_zero _
  · exact B.auxiliaryFrame j h hj
end GlobalTheory.Mem.Pre
