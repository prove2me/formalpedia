-- Prove2me | solution 1 for GlobalTheory.T.modelLocalRing_essFiniteType_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:04:06.73991+00:00
-- url     : https://prove2.me/submissions/23ded59e-3439-4f23-b7c2-c5f28c7d06ae

import Mathlib
import Definitions.hex_c6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLocalRingEssFiniteTypeInt
import Definitions.hex_ce.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeSpanSupPow
import Definitions.hex_fc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLocalRingEssFiniteTypeIntStatement
import Theorems.hex_3e.hex_a1.Thm_GlobalTheory_Izumi_essFiniteType_int_O


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH GlobalTheory.Poinc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (M : RatModel o Ω) (x : M.Z), Algebra.EssFiniteType ℤ (M.O x) := by
  first | exact @GlobalTheory.Izumi.essFiniteType_int_O | exact GlobalTheory.Izumi.essFiniteType_int_O | (intros; apply GlobalTheory.Izumi.essFiniteType_int_O <;> assumption)
end _root_.GlobalTheory.T
