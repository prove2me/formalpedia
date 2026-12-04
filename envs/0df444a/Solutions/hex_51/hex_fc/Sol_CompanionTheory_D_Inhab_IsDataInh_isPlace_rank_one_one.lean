-- Prove2me | solution 1 for CompanionTheory.D.Inhab.IsDataInh.isPlace_rank_one_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:06:23.444195+00:00
-- url     : https://prove2.me/submissions/6a699a48-1124-4a9a-8945-c7b565993b0e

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
theorem _root_.solution : IsPlace product_first_partition (z0 1 1) (z0 1 1) (π0 1 1) (π0 1 1) :=
  isPlace_triv product_first_partition le_rfl rfl rfl rfl fun _ _ => rfl
end CompanionTheory.D.Inhab.IsDataInh
