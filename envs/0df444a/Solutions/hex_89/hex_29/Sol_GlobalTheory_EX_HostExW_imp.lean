-- Prove2me | solution 1 for GlobalTheory.EX.HostExW.imp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:14:01.91108+00:00
-- url     : https://prove2.me/submissions/97e17c9a-a4aa-4db6-a555-ac442652ca02

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_5b.hex_c9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_Analytic
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.GlobalTheoryTheory NumberField
variable {R : Ranks}
namespace GlobalTheory.EX
namespace HostExW
theorem _root_.solution {la : ℝ} {P P' : HostReq} (h : HostExW la P) (hP : ∀ c s R H q0, P c s R H q0 → P' c s R H q0) :
    HostExW la P' := by
  intro eps h1 h2
  obtain ⟨CT2, C8, C5, c6, Cb, x0, a1, a2, a3, a4, S, h⟩ := h eps h1 h2
  refine ⟨CT2, C8, C5, c6, Cb, x0, a1, a2, a3, a4, S, fun s b1 b2 b3 => ?_⟩
  obtain ⟨R, H, q0, c1, c2, c3, c4⟩ := h s b1 b2 b3
  exact ⟨R, H, q0, c1, c2, c3, hP _ _ _ _ _ c4⟩
end HostExW
end GlobalTheory.EX
