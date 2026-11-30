-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent.idealOf_annihilator_mul_relativeDifferent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:56:57.56524+00:00
-- url     : https://prove2.me/submissions/0f0d2ce6-9161-49b1-a913-c445c04932d3

import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_d2.hex_e5.Def_Formalism_DirichletDensity_HostDensityArith
import Definitions.hex_b7.hex_d2.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_AnnihilatorMulRelativeDifferent
import Theorems.hex_4d.hex_2e.Thm_Formalism_MainNotions_DIV_Bridge_LogAbsNormDifferent_annihilator_mul_relative_different
import Theorems.hex_93.hex_1c.Thm_Formalism_MainNotions_DIV_Bridge_LogAbsNormDifferent_idOf_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.placeRankTwoOne NumberField Formalism.FrobeniusOrbits
open scoped Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent
namespace Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) :
    idOf D τ (D.host.AA0 * ddEK D) = IsLocalization.coeSubmodule D.what₂.LL (JJ D τ) := by
  rw [annihilator_mul_relative_different, idOf_coe]; rfl
end Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent
