-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.mseg_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:51:14.731315+00:00
-- url     : https://prove2.me/submissions/65e49d9f-4418-4619-9c13-86eab0e9a2f1

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.QuotModel
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles GlobalTheory.CompanionTheory.Ar.Num
variable {o : Type*} [CommRing o] {Ω : Type*} [Field Ω] [Algebra o Ω]
namespace GlobalTheory.CompanionTheory.Ar.Num.QuotModel
theorem _root_.solution (t : Ω) (s : Unit → Fin 2) : mseg (pt t) s = ![1, t] (s ()) := by
  simp [mseg, pt]
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
