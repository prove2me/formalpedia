-- Prove2me | solution 2 for GlobalTheory.IntTerm.level_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:31.025805+00:00
-- url     : https://prove2.me/submissions/b28ff84b-932e-4e86-8e68-1510e248edea

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
open Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace GlobalTheory.IntTerm
theorem _root_.solution : D.host.g 0 * D.host.g 1 ≠ 0 :=
  mul_ne_zero (D.host.g_prime 0).ne_zero (D.host.g_prime 1).ne_zero
end GlobalTheory.IntTerm
