-- Prove2me | solution 1 for Formalism.IndefR.Eqv.atTauExUnique_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:18:45.220134+00:00
-- url     : https://prove2.me/submissions/8c721b46-be21-4f03-8afe-659d9fcdc353

import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_82.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousTensMap
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Theorems.hex_cd.hex_59.Thm_Formalism_IndefR_Eqv_matA_atH
import Theorems.hex_64.hex_d8.Thm_Formalism_IndefR_Eqv_matA_inj
import Theorems.hex_02.hex_46.Thm_Formalism_IndefR_Eqv_isAtTau_atH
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
theorem _root_.solution : AtTauExUnique D := by
  intro θ hθ V τ g hg
  obtain rfl := eq_thetaC D hθ
  refine ⟨atH D V τ g hg, isAtTau_atH D V τ g hg, fun h hh => ?_⟩
  apply matA_inj D V
  rw [matA_of_isAtTau D V hh, matA_atH]
end Formalism.IndefR.Eqv
