-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.theorem_S_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:20:13.117588+00:00
-- url     : https://prove2.me/submissions/7cc87daa-5da8-4f52-9bb2-4e6d526885f6

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters
import Theorems.hex_d3.hex_38.Thm_Formalism_MainNotions_BridgeLemma_theorem_S_family
import Theorems.hex_a3.hex_cc.Thm_P2M_Formalism_MainNotions_S_le_sC__sCl_a4a316ef1274


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (𝒞 : Formalism.MainNotions.FamClass) : AdmissibleBoundsFromSource.ClosedFormWithDensityConstant 𝒞 := fun gc ca =>
  ⟨1, one_pos, fun _ _ _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 3⟩, fun Fm _ _ hL =>
    theorem_S_family Fm gc ca (lt_of_lt_of_le (by norm_num) (le_sC'_sCl hL).2)⟩⟩
end Formalism.MainNotions.BridgeLemma
