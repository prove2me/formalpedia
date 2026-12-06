-- Prove2me | solution 1 for GlobalTheory.T.splitPlace_latticeStabilisers_fix_weilVacuum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:10:41.475062+00:00
-- url     : https://prove2.me/submissions/6b40b2c1-511a-474a-91eb-87b9cd773993

import Mathlib
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceLatticeStabilisersFixWeilVacuum
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceLatticeStabilisersFixWeilVacuumStatement
import Theorems.hex_53.hex_eb.Thm_GlobalTheory_PlaceTensor_splitVacuumFixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, SplitVacuumFixed D := by
  first | exact @GlobalTheory.PlaceTensor.splitVacuumFixed | exact GlobalTheory.PlaceTensor.splitVacuumFixed | (intros; apply GlobalTheory.PlaceTensor.splitVacuumFixed <;> assumption)
end _root_.GlobalTheory.T
