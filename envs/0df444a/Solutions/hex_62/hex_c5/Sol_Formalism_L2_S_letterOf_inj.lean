-- Prove2me | solution 1 for Formalism.L2.S.letterOf_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:05:29.892938+00:00
-- url     : https://prove2.me/submissions/d9633760-99c8-432f-902b-2f7af12beac6

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_f7.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_PtEquivApply
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Theorems.hex_23.hex_88.Thm_Formalism_L2_S_letter_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain ValuativeRel
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.S
namespace Formalism.L2.S
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) : Function.Injective fun w => letterOf (D.hcW w τ) := by
  have e : (fun w => letterOf (D.hcW w τ)) = D.s.letter := by
    funext w l
    exact (letter_eq D w τ l).symm
  rw [e]
  exact D.s.letter_inj
end Formalism.L2.S
