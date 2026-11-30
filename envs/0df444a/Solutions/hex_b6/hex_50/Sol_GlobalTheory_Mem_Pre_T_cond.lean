-- Prove2me | solution 1 for GlobalTheory.Mem.Pre.T_cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:38:39.477299+00:00
-- url     : https://prove2.me/submissions/25a45a4d-162f-4b5e-ae80-37ee6b65af2f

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
theorem _root_.solution : ∀ u, B.T u % (B.host.QS * B.host.q * B.host.d) = 1 :=
  fun u => (B.level_cond _ (B.T_level u)).2
end GlobalTheory.Mem.Pre
