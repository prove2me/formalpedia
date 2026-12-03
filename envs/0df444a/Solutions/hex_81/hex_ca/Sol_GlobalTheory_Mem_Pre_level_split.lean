-- Prove2me | solution 1 for GlobalTheory.Mem.Pre.level_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:11:08.378005+00:00
-- url     : https://prove2.me/submissions/48b316ec-2155-476d-b9f8-bd3333d35a34

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Theorems.hex_5d.hex_ca.Thm_GlobalTheory_Mem_cls_eq_splitK_of_cond
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK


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
theorem _root_.solution : ∀ p ∈ B.host.levelPrimes, B.host.cls p = .splitK :=
  fun p hp => cls_eq_splitK_of_cond B.host (B.level_cond p hp).2
end GlobalTheory.Mem.Pre
