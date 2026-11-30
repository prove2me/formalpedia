-- Prove2me | solution 1 for Formalism.D5.trivH_psC
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T14:06:58.024446+00:00
-- url     : https://prove2.me/submissions/ed47a2a7-0dec-4dd5-910a-0933f483ade0

import Definitions.hex_14.hex_3a.Def_Formalism_ThickAverageLoss_ParametersAveragedDifferenceBound
import Definitions.hex_a3.hex_52.Def_Formalism_ThickAverageLoss_PartnersToFactorsAt
import Definitions.hex_02.hex_8e.Def_Formalism_ThickAverageLoss_ThickAverageProofs_ThickAverage
import Theorems.hex_29.hex_2c.Thm_Formalism_D5_signZModTwo_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.D5
open Formalism Formalism.CMTypeGaloisData Formalism.WT Formalism.WeightedSieveThreeParameter
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
namespace Formalism.D5
theorem _root_.solution (Hs : CycHost H) : TrivH Hs.psC := by
  unfold TrivH
  intro h
  simp [Hs.psC_apply, signZModTwo_zero]
end Formalism.D5
