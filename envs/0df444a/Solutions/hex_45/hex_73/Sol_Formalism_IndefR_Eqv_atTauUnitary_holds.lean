-- Prove2me | solution 1 for Formalism.IndefR.Eqv.atTauUnitary_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:21:39.105268+00:00
-- url     : https://prove2.me/submissions/fbba01a5-ce15-48b2-92bd-8d4d83798619

import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_82.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousTensMap
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Theorems.hex_ee.hex_43.Thm_Formalism_IndefR_Eqv_matA_unitary
import Theorems.hex_42.hex_8e.Thm_Formalism_IndefR_Eqv_matA_of_isAtTau
import Theorems.hex_1f.hex_e2.Thm_Formalism_IndefR_Eqv_eq_thetaC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
open Classical
variable (D : D7)
variable (V : HSp D)
namespace Formalism.IndefR.Eqv
theorem _root_.solution : AtTauUnitary D := by
  intro θ hθ V τ g h hh
  obtain rfl := eq_thetaC D hθ
  have hm := matA_of_isAtTau D V hh
  have hu := congrArg (fun M => M.map (psiT D τ)) (matA_unitary D V h)
  rw [Matrix.map_mul, Matrix.map_mul, cT_map_psiT, JR_map_psiT, hm, psi_atM, if_pos rfl] at hu
  exact hu
end Formalism.IndefR.Eqv
