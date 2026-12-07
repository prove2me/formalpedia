-- Prove2me | solution 2 for Formalism.D5.signZModTwo_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:49.27104+00:00
-- url     : https://prove2.me/submissions/0dc7189e-fe85-4079-88b3-11df5354b243

import Definitions.hex_14.hex_3a.Def_Formalism_ThickAverageLoss_ParametersAveragedDifferenceBound
import Definitions.hex_a3.hex_52.Def_Formalism_ThickAverageLoss_PartnersToFactorsAt
import Definitions.hex_02.hex_8e.Def_Formalism_ThickAverageLoss_ThickAverageProofs_ThickAverage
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
theorem solution : sgn2 1 = -1 := by 
  first | rfl | exact map_one _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
