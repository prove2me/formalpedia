-- Prove2me | solution 1 for CompanionTheory.D.Inhab.IsDataInh.isPlace_rank_two_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:06:29.215548+00:00
-- url     : https://prove2.me/submissions/60e67f34-a589-4dd9-8337-97f682ca6f4f

import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_c8.hex_d3.Def_Formalism_HermitianCurvature_CompositeFormulaLevelZero
import Definitions.hex_a0.hex_fc.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_IsData
import Theorems.hex_fa.hex_5a.Thm_CompanionTheory_D_Inhab_IsDataInh_isPlace_triv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Inhab CompanionTheory.D.Inhab.IsDataInh
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5
namespace CompanionTheory.D.Inhab.IsDataInh
theorem _root_.solution : IsPlace placeRankTwoOne (z0 2 1) (z0 2 1) (π0 2 1) (π0 2 1) :=
  isPlace_triv placeRankTwoOne (by decide) rfl rfl rfl fun _ _ => rfl
end CompanionTheory.D.Inhab.IsDataInh
